import Neutral.RunRec
import Neutral.Widths
import Neutral.Fresh
/-! Exact places for the ALM §4 step and Theorem 3.10.
The third bullet of that theorem is a conclusion about the
expanded order and is proved below from the very same step. -/
namespace Neutral.Long.Aside
open Moore Continuum Cardinal Set ListStep.Prefix
open Moore.Iteration (Surjects)
open scoped Classical
noncomputable section
variable {θ : K} {M : K → Prop} {L : Book θ}

structure Tests (L : Book θ) where
  genuineTotal : ∀ i, Preorder (Past L i) → Prop
  semi : Rule L
  complete : Rule L

variable {T : Tests L}

def Allowed (T : Tests L) : Rule L := fun i O F =>
  Law O F ∧ T.semi i O F ∧ T.complete i O F ∧
    @Surjects (Next L i) F (Index ℵ₁) (Past L i)

structure Preservation (T : Tests L) : Prop where
  prior : ∀ W i, Safe (Allowed T) W (Iio i) → T.genuineTotal i (W.before i)
  limit : ∀ W, Safe (Allowed T) W Set.univ → @TotalProper (Whole L) W.last

variable (s : Source θ M)
abbrev Labels (s : Source θ M) := alphabet s.line
abbrev big (s : Source θ M) := (Iteration.Ground.Prepared.of_inaccessible s.inaccessible).large

abbrev Here (L : Book θ) (a : Logic.Claim) (i : Stage θ) :=
  Option a.U → SmallName θ (Past L i)

def Gives (s : Source θ M) (a : Logic.Claim)
    (i : Stage θ) (F : Preorder (Next (Labels s) i)) (u : Here (Labels s) a i) :=
  @Answer θ _ F (big s) a (up (blank _ i)) (SmallName.map up ∘ u)

structure Single (s : Source θ M) (a : Logic.Claim) (t : Tests (Labels s)) : Prop where
  step : ∀ i (O : Preorder (Past (Labels s) i)),
    t.genuineTotal i O → (∀ p, O.le p (blank _ i)) →
    #(Past (Labels s) i) < (s.line i).a →
    #(Set (Past (Labels s) i × Index ℵ₁ × Index (s.line i).c)) ≤ #((Labels s) i) →
    ∀ u : Here (Labels s) a i, @Ready θ a _ O _ u → (∀ k, Narrow (u k)) →
    ∃ F, Law O F ∧ t.semi i O F ∧ t.complete i O F ∧
      @Surjects _ F (Index ℵ₁) (Index (s.line i).c) ∧ Gives s a i F u

variable {s} {a : Logic.Claim} {t : Tests (Labels s)} {i : Stage θ}

def Scheduled (s : Source θ M) (a : Logic.Claim) (t : Tests (Labels s)) : Rule (Labels s) :=
  fun i O F =>
  Allowed t i O F ∧
    (0 < i.toOrd.val → @Surjects _ F (Index ℵ₁) i.toOrd.val.ToType) ∧
    ∀ x : Question θ a (Whole (Labels s)), agenda θ _ i = some x →
      @Ready θ a _ O _ (front x i) → Gives s a i F (front x i)

theorem next_order (r : Single s a t) (i) (O : Preorder (Past (Labels s) i))
    (m : t.genuineTotal i O) (hi : ∀ p, O.le p (blank _ i))
    (u : Here (Labels s) a i) (v : @Ready θ a _ O _ u) (n : ∀ k, Narrow (u k)) :
    ∃ F, Allowed t i O F ∧ (0 < i.toOrd.val → @Surjects _ F (Index ℵ₁) i.toOrd.val.ToType) ∧
      Gives s a i F u := by
  obtain ⟨l,k⟩ := s.separation i
  obtain ⟨F,b,z,c,d,g⟩ := r.step i O m hi k (s.letter_room i) u v n
  let _ := F
  have ac := ((s.line i).ab.trans (s.line i).bc).le.trans (mk_ord_toType _).ge
  refine ⟨F,⟨b,z,c,shrink d (k.le.trans ac)⟩,?_,g⟩
  intro p
  have : Nonempty i.toOrd.val.ToType := ⟨Ordinal.ToType.mk ⟨0,p⟩⟩
  apply shrink d
  rw [mk_toType,← past_card]
  exact l.le.trans ac

end
end Neutral.Long.Aside
