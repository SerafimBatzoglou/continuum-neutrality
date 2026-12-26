import PaperII.CHFirstArithmetic
/-! # Validating the pool and the coded membership tests -/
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


structure Display (R : ReadingData e) (v : ℕ → Obj (Fiber e)) : Prop where
  mu : v 0 = ground _ ω₁
  omega : v 1 = ground _ ω
  key : ∀ (i : I) p, (ground _ (lv i) ∈ᴮ v 7).atCond p ↔ (D.key i).atCond p.base
  bit : ∀ (d : I) (n : ℕ),
    (bSet.pair (ground _ (lv d)) (ground _ n) ∈ᴮ v 14) = R.g 14 [lv d,n]
  plus : v 17 = arithName _ CHFirst.plus
  times : v 18 = arithName _ CHFirst.times
  pool : v 19 = R.pool
  rel : v 20 = R.rel
  idx : v 21 = arithName _ CHFirst.idx

variable (V : R.Display v)

theorem pair_bit (V : R.Display v) (h : (R.code d).pick p z) (k : ℕ) :
    Local p (bSet.pair (ground _ (lv d)) (ground _ k) ∈ᴮ v 14) (z.word k = true) := by
  rw [V.bit]
  exact R.bit_at h k

def joined (v : ℕ → Obj (Fiber e)) (d : I) (i j : O) :=
  exO ω fun k => triple (arithName _ idx) i j k ⊓ bSet.pair (ground _ (lv d)) (ground _ k) ∈ᴮ v 14

theorem joined_at (V : R.Display v) (h : (R.code d).pick p z) (i j : ℕ) :
    Local p (joined v d i j) (ALM.link z.word i j) := by
  refine (Local.exN (F := fun k => idx i j k ∧ z.word k = true) fun k =>
    (arith_at p idx i j k).and (R.pair_bit V h k)).cast ?_
  simp only [idx,addr,ALM.link,exists_eq_left']

def atSet (d : I) (i : O) (x : Obj (Fiber e)) :=
  bSet.pair (ground _ (lv d)) (bSet.pair (ground _ i) x) ∈ᴮ R.rel

theorem entry (h : (R.code d).pick p z) (i : ℕ) (w : R.Sample) :
    Local p (R.atSet d i (R.value w)) (z.sets i = ZFSet.mk (R.rep w)) :=
  R.has_rel h _ _

theorem total_at (V : R.Display v) (h : (R.code d).pick p z) :
    (raw (Function.update v 50 (ground _ (lv d))) ACode.Bits.total).atCond p := by
  simp [ACode.Bits.total,allN,raw,V.pool,V.rel,V.omega,forallB_ground,PsiBool.tuple,
    pool,forallB_family,someB_family]
  apply all_num.mpr
  intro i
  refine (some_at ..).mpr fun q l => ⟨q,le_rfl,R.sample h i,(R.entry h i _ q l).mpr ?_,
    (all_at ..).mpr fun w => (imp_at ..).mpr ?_⟩
  · rw [at_sample,z.rep_eq]
  intro r k m
  exact (rep_same (R.rep w) (R.rep (R.sample h i)) r).mpr
    (by rw [at_sample,z.rep_eq]; exact ((R.entry h i w r (k.trans l)).mp m).symm)

def transit (v : ℕ → Obj (Fiber e)) (d : I) (j : O) (w : R.Sample) :=
  forallB (R.value w) (fun x => exO ω fun i =>
    joined v d i j ⊓ (x ∈ᴮ R.pool ⊓ R.atSet d i x)) ⊓
  allO ω fun i => joined v d i j ⟹ᵇ ⨅ w' : R.Sample, (R.atSet d i (R.value w') ⟹ᵇ
    (R.value w' ∈ᴮ R.value w))

theorem transit_at (V : R.Display v) (h : (R.code d).pick p z)
    (j : ℕ) (w : R.Sample) (m : z.sets j = ZFSet.mk (R.rep w)) :
    (R.transit v d j w).atCond p := by
  refine ⟨?_,all_num.mpr fun i => (imp_at ..).mpr fun q l g =>
    (all_at ..).mpr fun y => (imp_at ..).mpr ?_⟩
  · have upper : ∀ x : PSet.{0}, ZFSet.mk x ∈ ZFSet.mk (R.rep w) →
        (exO ω fun i => joined v d i j ⊓ (bSet.check x ∈ᴮ R.pool ⊓ R.atSet d i (bSet.check x))).atCond p := by
      intro x t
      obtain ⟨i,hi,eq⟩ := (z.trans j _).mp (m.symm ▸ t)
      exact exO_at (natCast_lt_omega0 i) ⟨(R.joined_at V h i j).of hi,
        R.has_pool h i x eq,(R.has_rel h i x).of eq⟩
    unfold value
    generalize R.rep w = y at upper ⊢
    cases y with
    | mk X f =>
      rw [show (bSet.check (PSet.mk X f) : Obj (Fiber e)) = family (fun x => bSet.check (f x)) from rfl,
        forallB_family]
      exact (all_at ..).mpr fun x => upper (f x)
        (ZFSet.mk_mem_iff.mpr ⟨x,PSet.Equiv.refl _⟩)
  intro r k u
  have z' := (R.entry h i y r (k.trans l)).mp u
  exact (rep_mem (R.rep y) (R.rep w) r).mpr (by
    rw [← m,← z']
    exact (z.trans j _).mpr ⟨i,(R.joined_at V h i j q l).mp g,rfl⟩)

theorem transitive_at (V : R.Display v) (h : (R.code d).pick p z) :
    (raw (Function.update v 50 (ground _ (lv d))) ACode.Bits.transitive).atCond p := by
  simp [ACode.Bits.transitive,ACode.Bits.linked,allN,exN,raw,V.pool,V.rel,V.idx,V.omega,
    forallB_ground,someB_ground,PsiBool.tuple,pool,forallB_family]
  apply all_num.mpr
  intro j
  refine (all_at ..).mpr fun w => (imp_at ..).mpr fun q l m => ?_
  exact R.transit_at V ((R.code d).down l h) j w ((R.entry h j w q l).mp m)

end ReadingData
end
end PaperII.CHFirst
