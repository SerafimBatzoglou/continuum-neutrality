import PaperII.CHFirstPresent
/-! # The marked pairs record exactly the initial segment of the key -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Cardinal
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


variable [Nonempty P]
open Moore.Bounded Moore.Arithmetic ACode.Bits Check.Arithmetic

namespace ReadingData
variable (R : ReadingData e) {p : Fiber e} {d : I} {z : RowCode d} {v : ℕ → Obj (Fiber e)}
local infixr:54 " ⟹ᵇ " => implies


def markB (v : ℕ → Obj (Fiber e)) (d : I) (i j : O) :=
  exO ω fun n =>
    ((ground _ i ∈ᴮ v 7 ⊓ exO ω fun l => natZero l ⊓ natNext l n) ⊔
      ((ground _ i ∈ᴮ v 7)ᶜ ⊓ natZero n)) ⊓
    (bSet.pair (ground _ i) (ground _ n) ∈ᴮ R.pool ⊓
      R.atSet d j (bSet.pair (ground _ i) (ground _ n)))

theorem markB_at (V : R.Display v) (h : (R.code d).pick p z) {i : I} (l : i < d)
    {j : ℕ} (m : z.sets j = ZFSet.pair i.toOrd.val.toZFSet (ALM.mark z.key i)) :
    (R.markB v d (lv i) j).atCond p := by
  have known := (Fiber.coherent R.before h).1 i l
  have key : Local p (ground _ (lv i) ∈ᴮ v 7) (i ∈ z.key) :=
    fun q a => (V.key _ q).trans (known _ (Fiber.base_le a))
  let n : ℕ := if i ∈ z.key then 1 else 0
  have w : ((n : O).toZFSet) = ALM.mark z.key i := by
    by_cases t : i ∈ z.key <;> simp [n,ALM.mark,t]
  let x := PSet.pSet_pair (PSet.ordinalMk (lv i)) (PSet.ordinalMk (n : O))
  have mx : z.sets j = ZFSet.mk x := by
    rw [m,← w]
    rfl
  have y := R.has_pool h j x mx
  have t := (R.has_rel h j x).of mx
  unfold x at y t
  rw [rep_pair] at y t
  refine exO_at (natCast_lt_omega0 n) ⟨?_,y,t⟩
  by_cases f : i ∈ z.key
  · have e : n = 1 := ite_eq_left f
    exact fun r k => ⟨r,le_rfl,Or.inl ⟨(key r k).mpr f,exO_at (natCast_lt_omega0 0)
      ⟨(zero_local r 0).of (zero_iff.mpr rfl),(next_local r 0 n).of (next_iff.mpr e.symm)⟩⟩⟩
  have e : n = 0 := ite_eq_right f
  exact fun r k => ⟨r,le_rfl,Or.inr ⟨(key.neg r k).mpr f,(zero_local r n).of (zero_iff.mpr e)⟩⟩

def marked_at (v : ℕ → Obj (Fiber e)) (d : I) : Value (Fiber e) :=
  let bit (k : O) := bSet.pair (ground _ (lv d)) (ground _ k) ∈ᴮ v 14
  allO ω₁ (fun i => less i (lv d) ⟹ᵇ exO ω fun j =>
    (exO ω fun k => isOdd _ j k ⊓ bit k) ⊓ R.markB v d i j) ⊓
  allO ω fun j => exO ω fun k => isOdd _ j k ⊓
    (bit k ⟹ᵇ exO ω₁ fun i => less i (lv d) ⊓ R.markB v d i j)

theorem marked (V : R.Display v) (h : (R.code d).pick p z) : (R.marked_at v d).atCond p := by
  refine ⟨all_lv.mpr fun i => (imp_at ..).mpr ?_,all_num.mpr fun j =>
    exO_at (natCast_lt_omega0 (2*j+1)) ⟨(isOdd_at p j _).of rfl,(imp_at ..).mpr ?_⟩⟩
  · intro q k m
    have l := (Local.lt q i d).get m
    obtain ⟨j,a,b⟩ := (z.marks _).mp ⟨i,l,rfl⟩
    exact exO_at (natCast_lt_omega0 j)
      ⟨exO_at (natCast_lt_omega0 (2*j+1)) ⟨(isOdd_at q j _).of rfl,(R.pair_bit V h _ q k).mpr a⟩,
        Value.down _ k (R.markB_at V h l b)⟩
  intro q k m
  obtain ⟨i,l,t⟩ := (z.marks _).mpr ⟨j,(R.pair_bit V h _ q k).mp m,rfl⟩
  exact exO_at (lv_lt i) ⟨(Local.lt q _ _).of l,Value.down _ k (R.markB_at V h l t)⟩

theorem marks_at (V : R.Display v) (h : (R.code d).pick p z) :
    (raw (Function.update v 50 (ground _ (lv d))) ACode.Bits.marks).atCond p := by
  simp (config := {decide := true}) only [Function.update_apply,ite_false,ite_true,
    List.map_cons,List.map_nil,ACode.Bits.marks,ACode.Bits.selected,ACode.Bits.mark,ACode.Bits.digit,allI,exI,allN,exN,
    Moore.Arithmetic.Odd,Moore.Arithmetic.add,Moore.Arithmetic.next,Moore.Arithmetic.zero,
    raw,V.omega,V.mu,V.plus,V.pool,V.rel,forallB_ground,someB_ground,PsiBool.tuple,ground_lt_val]
  exact R.marked V h

theorem presentations_at (V : R.Display v) (p : Fiber e) :
    (raw v ACode.Bits.presentations).atCond p := by
  rw [ACode.Bits.presentations,allI,raw,V.mu,forallB_ground]
  refine all_lv.mpr fun i => Value.regular _ ?_
  intro q _
  obtain ⟨r,l,z,h⟩ := (R.code i).full q
  exact ⟨r,l,R.total_at V h,R.transitive_at V h,R.marks_at V h⟩

end ReadingData
end
end PaperII.CHFirst
