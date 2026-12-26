import Neutral.CHRules
/-! Recursion through ω₂. At each stage only the earlier tests are
used to establish eligibility. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section

abbrev Segment (i : Stage) := ∀ j : Stage, j < i → Preorder (Next j)
abbrev upto {i : Stage} (f : Segment i) : Preorder (Past i) where
  le p q := ∀ j, ∀ l : j < i, (f j l).le (p.view j) (q.view j)
  le_refl p j l := (f j l).le_refl _
  le_trans _ _ _ x y j l := (f j l).le_trans _ _ _ (x j l) (y j l)

@[instance_reducible] def build (i : Stage) (f : Segment i) (b : Logic.Claim) (T : Tests) : Preorder (Next i) := by
  classical
  exact if h : ∃ F, Allowed T i (upto f) F ∧ Delivers b i (upto f) F then h.choose
    else Preorder.lift (fun _ => (0 : ℕ))

variable {b : Logic.Claim} {T : Tests}

@[instance_reducible] def iterate (b : Logic.Claim) (T : Tests) : Run :=
  (wellFounded_lt (α := Stage)).fix (C := fun i => Preorder (Next i))
    (fun i f => build i f b T)

def Works (b : Logic.Claim) (T : Tests) (W : Run) :=
  ∀ i, Allowed T i (W.before i) (W i) ∧ Delivers b i (W.before i) (W i)

theorem runs (r : Rules b T) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) : Works b T (iterate b T) := by
  let W := iterate b T
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e := eligible r W (i := i) (fun j l => (ih j l).1)
    let f : Segment i := fun j _ => W j
    have a : W i = build i f b T := WellFounded.fix_eq _ _ _
    have t : ∃ F, Allowed T i (upto f) F ∧ Delivers b i (upto f) F :=
      stage r ch h (W.before i) e
    change Allowed T i (upto f) (W i) ∧ Delivers b i (upto f) (W i)
    rw [a,build,dite_eq_left t]
    exact t.choose_spec

namespace Works
variable {W : Run} (y : Works b T W)

include y in
theorem valid : W.Valid := fun i => (y i).1.law

include y in
theorem prior (r : Rules b T) (i) : Eligible T i (W.before i) :=
  eligible r W fun j _ => (y j).1

include y in
theorem endOrder (r : Rules b T) :
    @TotalProper Whole W.last ∧ @ChainCondition two Whole W.last :=
  r.preserve W univ (fun _ _ _ _ => trivial) fun i _ => (y i).1
end Works
end
end Neutral.CH
