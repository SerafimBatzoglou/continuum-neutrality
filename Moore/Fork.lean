import Moore.Filtered
import Moore.Branches

/-!
# A two-point test for a specializing step

The low set of a label contains all possible predecessors and labels
of the same node. A legal pair cannot both clash with a label outside
the union of their low sets. This is precisely the tree fact about two
predecessors of one node. The proof works with positive decisions only.
-/

namespace Moore.Fiber

open Set Cardinal
open Continuum (CCC Compatible)
open Moore.Branches

variable {P Q X : Type} [Preorder P] [Preorder Q]

def Apart (Y : P → X → X → Prop) (p : P) (x y : X) : Prop :=
  ∀ q ≤ p, ¬ Y q x y

theorem Apart.down {Y : P → X → X → Prop} {p q : P} {x y : X}
    (h : Apart Y p x y) (l : q ≤ p) : Apart Y q x y :=
  fun r hr => h r (hr.trans l)

structure Fork (Y : P → X → X → Prop) where
  down : ∀ {p q x y}, q ≤ p → Y p x y → Y q x y
  symm : ∀ {p x y}, Y p x y → Y p y x
  low : X → Set X
  small : ∀ x, (low x).Countable
  law : ∀ {p x y z}, Y p x x → Y p y y → Y p z z → Y p x y → x ≠ y →
    z ∉ low x → z ∉ low y → Apart Y p x z → Apart Y p y z → False

/-- The ccc restricted to singleton entries in the new coordinate. -/
def Singles (Y : P → X → X → Prop) : Prop :=
  ∀ {I : Type} [Uncountable I] (p : I → P) (x : I → X), (∀ i, Y (p i) (x i) (x i)) →
    ∃ i j, i ≠ j ∧ ∃ s, s ≤ p i ∧ s ≤ p j ∧ Y s (x i) (x j)

/-- The data needed for a complete projection. -/
structure Project (π : P → Q) : Prop where
  mono : Monotone π
  lift : ∀ p q, q ≤ π p → ∃ r ≤ p, π r = q

/-- Pullback square, with the base component shared. -/
abbrev Double (π : P → Q) := {u : P × P // π u.1 = π u.2}

variable {π : P → Q} {Y : Q → X → X → Prop}

theorem Project.apart (pr : Project π) {p : P} {x y : X} (h : Apart (Y ∘ π) p x y) :
    Apart Y (π p) x y := by
  intro q hq hy
  obtain ⟨r,hr,he⟩ := pr.lift p q hq
  exact h r hr (show Y (π r) x y by rw [he]; exact hy)

def Fork.pull (f : Fork Y) (pr : Project π) : Fork (Y ∘ π) where
  down h := f.down (pr.mono h)
  symm h := f.symm h
  low := f.low
  small := f.small
  law u v w t ne h k a b := f.law u v w t ne h k (pr.apart a) (pr.apart b)

theorem compatible_outside {R : Type} [Preorder R] (cc : CCC R) (d : Level → R)
    (C : Level → Set Level) (hc : ∀ i, (C i).Countable) :
    ∃ i j, j ∉ C i ∧ Compatible (d i) (d j) := by
  choose g hg using fun i => exists_strict_bound (hc i)
  let S := {i : Level | ∀ k < i, g k < i}
  have hu : ¬S.Countable := by
    intro h
    obtain ⟨δ,hδ,hfix⟩ := closure_point g h
    exact lt_irrefl δ (hδ δ hfix)
  have := subtype_uncountable hu
  obtain ⟨i,j,ne,r,h,k⟩ := ccc_pair cc (fun i : S => d i.val)
  have diff : i.val ≠ j.val := fun he => ne (Subtype.ext he)
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ⟨i,j,fun m => (j.property i lt).asymm (hg i _ m),r,h,k⟩
  · exact ⟨j,i,fun m => (i.property j lt).asymm (hg j _ m),r,k,h⟩

/-- The pullback-square argument directly at the level of named finite
conditions. If the larger prefix had a new uncountable chain, splitting
it over the smaller prefix would violate the square chain condition. -/
theorem Singles.pull (single : Singles Y) (f : Fork Y) (pr : Project π)
    (cc : CCC P) (sq : CCC (Double π)) : Singles (Y ∘ π) := by
  classical
  intro I inst p x good
  by_contra! bad
  have sparse (s : Set X) (hs : s.Countable) : (x ⁻¹' s).Countable := by
    have fibers (z : X) : {i | x i = z}.Countable := by
      by_contra h
      have := subtype_uncountable h
      obtain ⟨i,j,ne,r,u,v⟩ := ccc_pair cc (fun i : {i | x i = z} => p i)
      apply bad i j (fun he => ne (Subtype.ext he)) r u v
      have eq : x j = x i := j.property.trans i.property.symm
      rw [eq]
      exact f.down (pr.mono u) (good i)
    apply (hs.biUnion fun z _ => fibers z).mono
    intro i hi
    exact mem_iUnion₂.mpr ⟨x i,hi,rfl⟩
  obtain ⟨b,hb⟩ := large_cone cc p
  let V := {i | Compatible b (p i)}
  have vbig : ℵ₁ ≤ #V := aleph_one_le_iff.mpr (lt_of_not_ge fun le =>
    hb b le_rfl (le_aleph0_iff_set_countable.mp le))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (level_card.le.trans vbig)
  let a (i : Level) := (e i).val
  choose q hq hqa using fun i : Level => (e i).property
  have split (i : Level) : ∃ (d : Double π) (j k : I),
      d.val.1 ≤ p j ∧ d.val.2 ≤ p k ∧ d.val.1 ≤ p (a i) ∧ d.val.2 ≤ p (a i) ∧
      x j ≠ x k ∧ Y (π d.val.1) (x j) (x k) := by
    let S := {j | Compatible (q i) (p j)}
    let W := x '' S
    have big : ¬W.Countable := fun h =>
      hb _ (hq i) ((sparse W h).mono (fun _ m => mem_image_of_mem x m))
    have : Uncountable W := subtype_uncountable big
    choose pick both value using fun z : W => z.property
    choose r hr hr' using fun j : W => both j
    obtain ⟨j,k,ne,z,hj,hk,hy⟩ := single (fun j => π (r j)) (fun j : W => x (pick j))
      (fun j => f.down (pr.mono (hr' j)) (good _))
    have diff : x (pick j) ≠ x (pick k) :=
      fun he => ne (Subtype.ext ((value j).symm.trans (he.trans (value k))))
    obtain ⟨u,hu,eu⟩ := pr.lift _ _ hj
    obtain ⟨v,hv,ev⟩ := pr.lift _ _ hk
    exact ⟨⟨(u,v),eu.trans ev.symm⟩,pick j,pick k,hu.trans (hr' j),hv.trans (hr' k),
      hu.trans ((hr j).trans (hqa i)),hv.trans ((hr k).trans (hqa i)),
      diff,show Y (π u) _ _ by rw [eu]; exact hy⟩
  choose d j k hj hk hu hv diff hy using split
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  let C (i : Level) := a ⁻¹' (x ⁻¹' ((f.low (x (j i)) ∪ f.low (x (k i))) ∪ {x (j i), x (k i)}))
  have hc (i) : (C i).Countable :=
    (sparse _ (((f.small _).union (f.small _)).union (countable_singleton _ |>.insert _))).preimage inj
  obtain ⟨i,l,avoid,w,u,v⟩ := compatible_outside sq d C hc
  have nz : x (a l) ∉ (f.low (x (j i)) ∪ f.low (x (k i))) ∪ {x (j i), x (k i)} := avoid
  have nj : j i ≠ a l := fun he => nz (Or.inr (Or.inl (congrArg x he.symm)))
  have nk : k i ≠ a l := fun he => nz (Or.inr (Or.inr (congrArg x he.symm)))
  have left := u.1.trans (hj i)
  have right := u.2.trans (hk i)
  have zl := v.1.trans (hu l)
  have zr := v.2.trans (hv l)
  have yk := f.down (pr.mono right) (good (k i))
  have ak : Apart Y (π w.val.2) (x (k i)) (x (a l)) :=
    pr.apart (fun t ht => bad _ _ nk t (ht.trans right) (ht.trans zr))
  rw [← w.property] at yk ak
  exact f.law (f.down (pr.mono left) (good (j i))) yk (f.down (pr.mono zl) (good (a l)))
    (f.down (pr.mono u.1) (hy i)) (diff i) (fun h => nz (Or.inl (Or.inl h)))
    (fun h => nz (Or.inl (Or.inr h)))
    (pr.apart (fun t ht => bad _ _ nj t (ht.trans left) (ht.trans zl))) ak

end Moore.Fiber
