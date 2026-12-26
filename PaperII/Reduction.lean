import PaperII.SmallP
import PaperII.SmallQ
import PaperII.HighPathJoint

/-! # Reduction to strict upper targets

Only the first statement at the smallest target uses measurables.
The second statement admits the same full range under inaccessibility alone. -/
namespace PaperII
open Cardinal Continuum Preparation Moore Moore.Iteration Neutral Logic Product
noncomputable section

structure InaccessibleCases (a : Claim) : Prop where
  positions : ∀ θ, θ.IsInaccessible → ∀ η, Target.Admissible η → AtIndex θ η a
  labels : ∀ θ, θ.IsInaccessible → ∀ κ, Labels θ κ → AtCardinal θ κ a

theorem qReduction (highQ : ∀ θ, θ.IsInaccessible → Above θ Q) :
    InaccessibleCases Q := by
  constructor
  · intro θ h η adm
    rcases lt_trichotomy η 2 with lt|rfl|gt
    · rcases Target.two lt with rfl|rfl
      · exact (one_pos.not_ge adm.1).elim
      exact ((smallQ h).atCardinal h).first
    · exact (HighPath.joint_model h).both.2.second
    exact at_index h (highQ θ h) adm gt
  rintro θ h κ (rfl|⟨l,e⟩)
  · exact (smallQ h).atCardinal h
  rcases l.eq_or_lt with rfl|d
  · exact (HighPath.joint_model h).both.2
  exact highLabel h (highQ θ h) d e

theorem reduction (highP : ∀ θ, θ.IsInaccessible → Above θ P)
    (highQ : ∀ θ, θ.IsInaccessible → Above θ Q) :
    MainTheorems P Q :=
  assemble (fun _ => smallP) (fun _ h => smallQ h.1)
    (fun _ => HighPath.joint_model) highP highQ

end
end PaperII
