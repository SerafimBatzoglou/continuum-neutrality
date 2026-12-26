import PaperII.HighRandomPrior
import PaperII.HighPathLiteral
import Neutral.Encode

/-! # A dependency code with prefix parameters

Of the five tags only the constant input varies over the prefix.
The ranks, gate connections and locations of the two kinds of lookup
are deterministic. In particular the validity test is unchanged. -/
namespace PaperII.HighRandom
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (some_at imp_at)
open scoped Classical
noncomputable section
namespace Decoder
open Neutral DBool Probability
variable {P X : Type} [Preorder P]
variable {p q : Cond P X} {G D : Data (Cond P X)} {δ : I}
    {v ρ : ℕ → I} {r : ℕ → Value P}

def merge (r : ℕ → Value P) (w : Moore.Word) (k : ℕ) : Value P :=
  if k.unpair.1 = 1 then r k.unpair.2.unpair.1 else Value.const P (w k = true)

structure Wiring (p : Cond P X) (G : Data (Cond P X)) (w : Moore.Word) (r : ℕ → Value P) (v ρ : ℕ → I) : Prop where
  pairs : Pairs p G
  bits : ∀ n : ℕ, cell G 23 ω n = Continuum.BooleanTest.pull Cond.proj (merge r w n)
  val : Labels p G 25 v
  rank : Labels p G 26 ρ

variable {r' : Moore.Word}
namespace Wiring
variable (w : Wiring p G r' r v ρ)
include w

theorem digit (tag i j : ℕ) : Moore.PsiBool.Stable p (dig G tag i j) (Continuum.BooleanTest.pull Cond.proj (merge r r' (Nat.pair tag (Nat.pair i j)))) := by
  intro q l
  constructor
  · intro a
    apply Value.regular
    intro t k
    obtain ⟨u,b,n,h⟩ := (some_at ..).mp a t k
    obtain ⟨m,j',r,y,z,f⟩ := (some_at ..).mp h u le_rfl
    obtain ⟨n',en⟩ := lt_omega0.mp n.toOrd.property
    obtain ⟨r',er⟩ := lt_omega0.mp r.toOrd.property
    change (G 28 [i,j,n.toOrd.val]).atCond m at y
    change (G 28 [tag,n.toOrd.val,r.toOrd.val]).atCond m at z
    change (cell G 23 ω r.toOrd.val).atCond m at f
    rw [en] at y z
    rw [er] at z f
    have mp := j'.trans (b.trans (k.trans l))
    obtain rfl := (w.pairs i j n' m mp).mp y
    obtain rfl := (w.pairs tag _ r' m mp).mp z
    rw [w.bits] at f
    exact ⟨m,j'.trans b,f⟩
  intro a
  refine exO_at (natCast_lt_omega0 (Nat.pair i j)) (exO_at
    (natCast_lt_omega0 (Nat.pair tag (Nat.pair i j)))
    ⟨(w.pairs _ _ _).down l |>.of rfl,(w.pairs _ _ _).down l |>.of rfl,?_⟩)
  rwa [w.bits]

theorem fixed (tag i j : ℕ) (h : tag ≠ 1) :
    Local p (dig G tag i j) (Code.bit r' tag i j) := by
  have e := w.digit tag i j
  simp only [merge,Nat.unpair_pair,ite_eq_right h] at e
  exact e

theorem input (i : ℕ) :
    Moore.PsiBool.Stable p (dig G (↑(1 : ℕ)) i (↑(0 : ℕ))) (Continuum.BooleanTest.pull Cond.proj (r i)) := by
  simpa only [merge,Nat.unpair_pair,↓reduceIte] using w.digit 1 i 0

theorem x (i j k : ℕ) : Local p (xd G i j k) (Code.xTest r' i j k) := by
  apply (Local.exN fun n => (w.pairs j k n).and (w.fixed 3 i n (by decide))).cast
  simp only [Code.xTest,exists_eq_left']

theorem c (i j k l : ℕ) : Local p (cd G i j k l) (Code.cTest r' i j k l) := by
  apply (Local.exN fun m => Local.exN fun n =>
    (w.pairs k l m).and ((w.pairs j m n).and (w.fixed 4 i n (by decide)))).cast
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

end Wiring

theorem Wiring.valid_at (w : Wiring p G r' r v ρ) (h : Code.Valid r' δ v ρ) :
    (valid G (lv δ)).atCond p := by
  refine ⟨all_num.mpr fun i => all_lv.mpr fun u => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_num.mpr fun i => all_num.mpr fun j => (imp_at ..).mpr fun q l a =>
      all_lv.mpr fun x => all_lv.mpr fun y => (imp_at ..).mpr fun s m b => (imp_at ..).mpr ?_,
    all_num.mpr fun i => all_num.mpr fun j => all_num.mpr fun k => (imp_at ..).mpr fun q l a =>
      all_lv.mpr fun x => (imp_at ..).mpr ?_,
    all_num.mpr fun i => all_num.mpr fun j => all_num.mpr fun k => all_num.mpr fun n =>
      (imp_at ..).mpr fun q l a => all_lv.mpr fun x => (imp_at ..).mpr ?_⟩
  · intro q l a
    obtain rfl := (w.val i j q l).mp a
    apply Value.down _ l
    exact ((Local.lt p u (v i)).iff (Local.exN fun n =>
      (w.fixed 0 i n (by decide)).and (w.val n u))).of (h.1 i u)
  · intro t k e
    obtain rfl := (w.rank i x s (m.trans l)).mp b
    obtain rfl := (w.rank j y t (k.trans (m.trans l))).mp e
    exact (lv_ord ..).mpr (h.2.1 i j ((w.fixed 2 i j (by decide) q l).mp a))
  · intro t k' e
    obtain rfl := (w.val j x t (k'.trans l)).mp e
    exact (lv_ord ..).mpr (h.2.2.1 i j k ((w.x i j k q l).mp a))
  · intro t k' e
    obtain rfl := (w.val j x t (k'.trans l)).mp e
    exact limit_at (lv_lt _) (h.2.2.2 i j k n ((w.c i j k n q l).mp a)) t

end Decoder
end
end PaperII.HighRandom
