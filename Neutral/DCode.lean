import Neutral.DArit
/-! Boolean verification of the deterministic parts of a dependency code. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal
open Continuum (Value)
open Continuum.Value (imp_at)
noncomputable section
variable {P : Type} [Preorder P] {p : P} {G : Data P} {r : Moore.Word}
  {v ρ : ℕ → I} {δ : I}

def label (G : Data P) (k : ℕ) (i j : O) := G k [ω,i,j]

def Labels (p : P) (G : Data P) (k : ℕ) (v : ℕ → I) :=
  ∀ (i : ℕ) (j : I), Local p (label G k i (lv j)) (v i = j)

def graph (G : Data P) (k : ℕ) := allO ω fun i => exO ω₁ fun u => allO ω₁ fun j =>
  agree (label G k i j) (same u j)

theorem graph_at {k : ℕ} (h : Labels p G k v) : (graph G k).atCond p :=
  all_num.mpr fun i => exO_at (lv_lt (v i))
    (all_lv.mpr fun j => ((h i j).iff (Local.eq p (v i) j)).of Iff.rfl)

def dig (G : Data P) (tag i j : O) :=
  exO ω fun n => exO ω fun k => G 28 [i,j,n] ⊓ (G 28 [tag,n,k] ⊓ cell G 23 ω k)

def xd (G : Data P) (i j k : O) :=
  exO ω fun n => G 28 [j,k,n] ⊓ dig G (↑(3 : ℕ)) i n

def cd (G : Data P) (i j k l : O) :=
  exO ω fun m => exO ω fun n =>
    G 28 [k,l,m] ⊓ (G 28 [j,m,n] ⊓ dig G (↑(4 : ℕ)) i n)

structure Wired (p : P) (G : Data P) (r : Moore.Word) (v ρ : ℕ → I) : Prop where
  pairs : Pairs p G
  bits : ∀ n : ℕ, Local p (cell G 23 ω n) (r n = true)
  val : Labels p G 25 v
  rank : Labels p G 26 ρ

namespace Wired
variable (w : Wired p G r v ρ)
include w

theorem digit (tag i j : ℕ) : Local p (dig G tag i j) (Code.bit r tag i j) := by
  apply (Local.exN fun n => Local.exN fun k =>
    (w.pairs i j n).and ((w.pairs tag n k).and (w.bits k))).cast
  simp only [Code.bit]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem x (i j k : ℕ) : Local p (xd G i j k) (Code.xTest r i j k) := by
  apply (Local.exN fun n => (w.pairs j k n).and (w.digit 3 i n)).cast
  simp only [Code.xTest,exists_eq_left']

theorem c (i j k l : ℕ) : Local p (cd G i j k l) (Code.cTest r i j k l) := by
  apply (Local.exN fun m => Local.exN fun n =>
    (w.pairs k l m).and ((w.pairs j m n).and (w.digit 4 i n))).cast
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩
end Wired

def valid (G : Data P) (δ : O) :=
  (allO ω fun i => allO ω₁ fun u => allO ω₁ fun j => implies (label G 25 i j)
    (agree (less u j) (exO ω fun n => dig G (↑(0 : ℕ)) i n ⊓ label G 25 n u))) ⊓
  ((allO ω fun i => allO ω fun j => implies (dig G (↑(2 : ℕ)) i j)
    (allO ω₁ fun a => allO ω₁ fun b => implies (label G 26 i a)
      (implies (label G 26 j b) (less b a)))) ⊓
  ((allO ω fun i => allO ω fun j => allO ω fun k => implies (xd G i j k)
    (allO ω₁ fun a => implies (label G 25 j a) (less a δ))) ⊓
  (allO ω fun i => allO ω fun j => allO ω fun k => allO ω fun l => implies (cd G i j k l)
    (allO ω₁ fun a => implies (label G 25 j a) (lim a)))))

theorem Wired.valid_at (w : Wired p G r v ρ) (h : Code.Valid r δ v ρ) :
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
      (w.digit 0 i n).and (w.val n u))).of (h.1 i u)
  · intro t k e
    obtain rfl := (w.rank i x s (m.trans l)).mp b
    obtain rfl := (w.rank j y t (k.trans (m.trans l))).mp e
    exact (lv_ord ..).mpr (h.2.1 i j ((w.digit 2 i j q l).mp a))
  · intro t k' e
    obtain rfl := (w.val j x t (k'.trans l)).mp e
    exact (lv_ord ..).mpr (h.2.2.1 i j k ((w.x i j k q l).mp a))
  · intro t k' e
    obtain rfl := (w.val j x t (k'.trans l)).mp e
    exact limit_at (lv_lt _) (h.2.2.2 i j k n ((w.c i j k n q l).mp a)) t
end
end Neutral.DBool
