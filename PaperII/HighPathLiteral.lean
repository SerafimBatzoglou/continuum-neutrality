import Neutral.DCode

/-!
# A Boolean NOR code of depth zero

Label i has truth value the input at floor(i/2). Its only leaf
is the negative literal written directly into the word. There are
no earlier dependencies, no table tests and no edges.
-/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Literal
open Neutral DBool
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {G D : Data P} {δ : I}

def code (s : ℕ → Value P) (k : ℕ) :=
  if (Nat.unpair k).1 = 1 then (s ((Nat.unpair (Nat.unpair k).2).1/2))ᶜ else ⊥

structure Wires (p : P) (G : Data P) (s : ℕ → Value P) : Prop where
  pair : Pairs p G
  bits : ∀ k : ℕ, cell G 23 ω k = code s k
  lab : Labels p G 25 (fun _ => Check.index 0)
  ord : Labels p G 26 (fun _ => Check.index 0)
  truth : ∀ i : ℕ, cell G 27 ω i = s (i/2)

variable {s : ℕ → Value P}
def leaf (X G : Data P) (δ i : O) :=
  dig G (↑(1 : ℕ)) i (↑(0 : ℕ)) ⊔
  ((exO ω fun j => exO ω fun k => xd G i j k ⊓
    exO ω₁ fun a => label G 25 j a ⊓ (less a δ ⊓ cell X 6 a k)) ⊔
  (exO ω fun j => exO ω fun k => exO ω fun l => cd G i j k l ⊓
    exO ω₁ fun a => exO ω₁ fun b =>
      label G 25 j a ⊓ (label G 25 l b ⊓ entry X a k b)))

def equations (X G : Data P) (δ : O) :=
  allO ω fun i => agree (cell G 27 ω i)
    ((leaf X G δ i)ᶜ ⊓ (exO ω fun j => dig G (↑(2 : ℕ)) i j ⊓ cell G 27 ω j)ᶜ)

def roots (X G : Data P) (δ : O) :=
  allO ω fun k => allO ω fun n =>
    implies (X 17 [k,k,n]) (agree (cell X 6 δ k) (cell G 27 ω n))

namespace Wires
variable (w : Wires p G s)
include w

theorem digit (tag i j : ℕ) : Stable p (dig G tag i j) (code s (Nat.pair tag (Nat.pair i j))) := by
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
    obtain rfl := (w.pair i j n' m mp).mp y
    obtain rfl := (w.pair tag _ r' m mp).mp z
    rw [w.bits] at f
    exact ⟨m,j'.trans b,f⟩
  intro a
  refine exO_at (natCast_lt_omega0 (Nat.pair i j)) (exO_at
    (natCast_lt_omega0 (Nat.pair tag (Nat.pair i j)))
    ⟨(w.pair _ _ _).down l |>.of rfl,(w.pair _ _ _).down l |>.of rfl,?_⟩)
  rwa [w.bits]

theorem off (tag i j : ℕ) (n : tag ≠ 1) : Local p (dig G tag i j) False := by
  have u := w.digit tag i j
  rw [code,Nat.unpair_pair,ite_eq_right n] at u
  exact u

theorem simple (i : ℕ) : Stable p (dig G (↑(1 : ℕ)) i (↑(0 : ℕ))) (s (i/2))ᶜ := by
  simpa only [code,Nat.unpair_pair,↓reduceIte] using w.digit 1 i 0

theorem x (i j k : ℕ) : Local p (xd G i j k) False := by
  apply (Local.exN fun n => (w.pair j k n).and (w.off 3 i n (by decide))).cast
  simp

theorem col (i j k l : ℕ) : Local p (cd G i j k l) False := by
  apply (Local.exN fun m => Local.exN fun n =>
    (w.pair k l m).and ((w.pair j m n).and (w.off 4 i n (by decide)))).cast
  simp


theorem valid_at (δ : I) : (valid G (lv δ)).atCond p := by
  refine ⟨all_num.mpr fun i => all_lv.mpr fun u => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_num.mpr fun i => all_num.mpr fun j => (imp_at ..).mpr fun q l a =>
      ((w.off 2 i j (by decide) q l).mp a).elim,
    all_num.mpr fun i => all_num.mpr fun j => all_num.mpr fun k => (imp_at ..).mpr fun q l a =>
      ((w.x i j k q l).mp a).elim,
    all_num.mpr fun i => all_num.mpr fun j => all_num.mpr fun k => all_num.mpr fun n =>
      (imp_at ..).mpr fun q l a => ((w.col i j k n q l).mp a).elim⟩
  intro q l a
  have e := (w.lab i j q l).mp a
  change Check.index 0 = j at e
  subst j
  apply Value.down _ l
  apply ((Local.lt p u _).iff (Local.exN fun n =>
    (w.off 0 i n (by decide)).and (w.lab n u))).of
  have small : (0 : O) < ω₁ := (natCast_lt_omega0 0).trans Syntax.small_omega
  simp only [false_and,exists_false,iff_false]
  intro gt
  have y := (lv_ord ..).mpr gt
  change lv u < (Check.index 0).toOrd.val at y
  rw [Check.index_val small] at y
  exact not_lt_of_ge zero_le y

omit w in
theorem impossible {f : Value P} {b : Value P} (h : Local p f False) :
    Local p (f ⊓ b) False := fun t k => ⟨fun e => (h t k).mp e.1,False.elim⟩

omit w in
theorem noex {f : O → Value P} (h : ∀ n : ℕ, Local p (f n) False) :
    Local p (exO ω f) False := (Local.exN h).cast (by simp)

omit w in
theorem absorb {x y z : Value P} (h : Stable p x y) (l : Local p z False) :
    Stable p (x ⊔ z) y := by
  have u : Stable p (x ⊔ z) (y ⊔ ⊥) := h.or l
  rwa [sup_bot_eq] at u

omit w in
theorem noor {x y : Value P} (h : Local p x False) (l : Local p y False) :
    Local p (x ⊔ y) False := (h.or l).cast (by simp)

theorem leaf_neg (D : Data P) (δ : O) (i : ℕ) : Stable p (leaf D G δ i) (s (i/2))ᶜ := by
  have z := w.simple i
  unfold leaf
  apply absorb z
  apply noor
  · apply noex
    intro j
    apply noex
    intro k
    exact impossible (w.x i j k)
  apply noex
  intro j
  apply noex
  intro k
  apply noex
  intro t
  exact impossible (w.col i j k t)


omit w in
theorem eqn {x y : Value P} (h : Stable p x y) : (agree x y).atCond p :=
  ⟨(imp_at ..).mpr fun _ k => (h _ k).mp,(imp_at ..).mpr fun _ k => (h _ k).mpr⟩

theorem equations_at (D : Data P) (δ : O) : (equations D G δ).atCond p := by
  refine all_num.mpr fun i => ?_
  rw [w.truth]
  have pos := (w.leaf_neg D δ i).neg
  rw [compl_compl] at pos
  have no := noex (p := p) (f := fun j => dig G (↑(2 : ℕ)) i j ⊓ cell G 27 ω j)
    (fun j => impossible (w.off 2 i j (by decide)))
  apply eqn
  exact fun q l => ⟨fun h => ⟨(pos q l).mpr h,
    fun t k z => (no _ (k.trans l)).mp z⟩,fun h => (pos q l).mp h.1⟩

end Wires

theorem roots_at {d : O} (h : Calc p D) (w : Wires p G (fun k => cell D 6 d k)) :
    (roots D G d).atCond p := by
  refine all_num.mpr fun k => all_num.mpr fun n => (imp_at ..).mpr ?_
  intro q l y
  obtain rfl := (h.add k k n q l).mp y
  rw [w.truth,show (k+k)/2 = k by omega]
  exact Wires.eqn (.refl _ _)

end Literal

end
end PaperII.HighPath
