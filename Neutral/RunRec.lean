import Neutral.LongFrame
/-! Recursion for a stage rule depending on the earlier order.
The same recursion is used with the total-properness and the
proper-iteration rules. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

abbrev Rule (L : Book θ) :=
  ∀ i : Stage θ, Preorder (Past L i) → Preorder (Next L i) → Prop

def Safe (test : Rule L) (W : Run L) (A : Set (Stage θ)) :=
  ∀ i ∈ A, test i (W.before i) (W i)
def Advances (test : Rule L) :=
  ∀ (W : Run L) i, Safe test W (Iio i) → ∃ F, test i (W.before i) F

abbrev Segment (L : Book θ) (i : Stage θ) := ∀ j : Stage θ, j < i → Preorder (Next L j)
abbrev upto {i : Stage θ} (f : Segment L i) : Preorder (Past L i) where
  le p q := ∀ j, ∀ l : j < i, (f j l).le (p.view j) (q.view j)
  le_refl _ j l := (f j l).le_refl _
  le_trans _ _ _ x y j l := (f j l).le_trans _ _ _ (x j l) (y j l)

@[instance_reducible] def extend (test : Rule L) (i : Stage θ) (f : Segment L i) :
    Preorder (Next L i) :=
  if k : ∃ F, test i (upto f) F then k.choose else Preorder.lift (fun _ => (0 : ℕ))

@[instance_reducible] def iterate (test : Rule L) : Run L :=
  (wellFounded_lt (α := Stage θ)).fix (C := fun i => Preorder (Next L i)) (extend test)

theorem works {test : Rule L} (r : Advances test) :
    ∀ i, test i ((iterate test).before i) (iterate test i) := by
  let W := iterate test
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let f : Segment L i := fun j _ => W j
    have a : W i = extend test i f := WellFounded.fix_eq _ _ _
    have t : ∃ F, test i (upto f) F := r W i ih
    change test i (upto f) (W i)
    rw [a,extend,dite_eq_left t]
    exact t.choose_spec

theorem prior_high {W : Run L} {i : Stage θ}
    (v : ∀ j < i, Law (W.before j) (W j)) (p : Past L i) :
    (W.before i).le p (Plan.blank L _) := by
  intro j k
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    apply (v j k).empty
    intro m g
    change (W m).le ((p.cut j).view m) (((Plan.blank L (Iio i)).cut j).view m)
    rw [Plan.earlier _ g,Plan.earlier _ g]
    exact ih _ g (lt_trans (show m < j from g) (show j < i from k))

end
end Neutral.Long
