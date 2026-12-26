import Neutral.Flatten
/-! Interface to ordinary interpretation of a finite iteration over
one prefix. Its collapse bits are indexed by *labels*. Lifting them
to mixtures is internal. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

abbrev P (i : Stage θ) := Past (labels θ) i
abbrev Q (i : Stage θ) := Next (labels θ) i
abbrev NameAt (i : Stage θ) (O : Preorder (P i)) :=
  @Mix.System (P i) (Index (cap i)) O

structure Tests (θ : K) where
  proper : ∀ i : Stage θ, ∀ O : Preorder (P i), NameAt i O → Prop
  does : ∀ i : Stage θ, ∀ O : Preorder (P i), NameAt i O → @Input (P i) O → Prop

variable {i : Stage θ} {O : Preorder (P i)}

def Represented (A : NameAt i O) (F : Preorder (Q i)) : Prop :=
  let _ := O
  ∃ c : Mix.Coding A (labels θ i), F = c.order

def Allowed (t : Tests θ) : Rule (labels θ) := fun i O F =>
  ∃ A, t.proper i O A ∧ Represented A F

structure Preservation (t : Tests θ) : Prop where
  prior : ∀ W i, Safe (Allowed t) W (Iio i) → @PhiTree.Proper (P i) (W.before i)
  limit : ∀ W, Safe (Allowed t) W Set.univ → @PhiTree.Proper (Whole (labels θ)) W.last

structure Single (t : Tests θ) : Prop where
  name : Components → ∀ i : Stage θ, ∀ O : Preorder (P i),
    (∀ p, O.le p (Plan.blank _ _)) → Room (cap i) →
    @FitsOrder _ O (cap i) → #i.toOrd.val.ToType < cap i →
    ∀ x : @Input (P i) O, ∃ A, t.proper i O A ∧ t.does i O A x ∧
      (0 < i.toOrd.val → Nonempty (@Mix.Assignment _ (Index (cap i)) O A
        (Index ℵ₁) i.toOrd.val.ToType))

def Scheduled (t : Tests θ) : Rule (labels θ) := fun i O F =>
  (∃ A, t.proper i O A ∧ t.does i O A (@page _ (labels θ) i O) ∧ Represented A F) ∧
    (0 < i.toOrd.val → @Surjects _ F (Index ℵ₁) i.toOrd.val.ToType)

variable {t : Tests θ} {F : Preorder (Q i)}
theorem allowed (s : Scheduled t i O F) : Allowed t i O F := by
  obtain ⟨A,m,_,u⟩ := s.1
  exact ⟨A,m,u⟩

theorem legal (s : Allowed t i O F) : Law O F := by
  obtain ⟨_,_,c,rfl⟩ := s
  exact c.law

theorem advances (pr : Preservation t) (r : Single t) : Advances (Scheduled t) := by
  intro W i h
  have good : Safe (Allowed t) W (Iio i) := fun j l => allowed (h j l)
  have high := prior_high (W := W) (i := i) fun j l => legal (good j l)
  obtain ⟨m,a,b⟩ := enough i
  let _ := W.before i
  obtain ⟨A,g,y,k⟩ := r.name components i (W.before i) high m
    (m.fits b (pr.prior W i good)) (by rw [mk_toType,← past_card]; exact a) (page i)
  obtain ⟨c⟩ := Mix.code A (m.letters b)
  refine ⟨c.order,⟨A,g,y,c,rfl⟩,?_⟩
  intro p
  have : Nonempty i.toOrd.val.ToType := ⟨Ordinal.ToType.mk ⟨0,p⟩⟩
  obtain ⟨d⟩ := k p
  exact d.flatten c

end
end Neutral.Long.Weak
