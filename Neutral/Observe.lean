import Neutral.Manuscript
/-! The initial three disjunctions. All three assertions have the
same interpretation of A, B and the two Moore sentences. -/
namespace Neutral.Initial
open Moore Logic Cardinal Continuum
noncomputable section
variable {a b : Claim} {P : Type} [Preorder P] [Nonempty P]
variable {θ κ : Cardinal.{0}}

abbrev X (a : Claim) := a.disjunction phi
abbrev Y (b : Claim) := b.disjunction phi
abbrev Z (a : Claim) := a.disjunction psi

theorem exactSize (u : ALM.Inputs a b)
    (x : (X a).TrueIn) (y : (Y b).TrueIn) (z : (Z a).TrueIn) :
    (𝔠 : Cardinal.{0}) = ℵ_ 2 := by
  by_cases p : Phi
  · rcases (Claim.disjunction_ok ..).mp z with h | h
    · exact le_antisymm ((power_le_power_left two_ne_zero
        (aleph0_le_aleph 1)).trans (ALM.count u h).le) p.lower
    exact Moore.exact_fixed p (psi_ok.mp h)
  have n := mt phi_ok.mp p
  have A := ((Claim.disjunction_ok ..).mp x).resolve_right n
  have B := ((Claim.disjunction_ok ..).mp y).resolve_right n
  exact (u.prop23 A B).trans (ALM.count u A)

theorem joint (pfa : PhiTree.PFA) (a b : Claim) :
    (X a).TrueIn ∧ (Y b).TrueIn ∧ (Z a).TrueIn := by
  have u := phi_ok.mpr pfa.phi
  exact ⟨(Claim.disjunction_ok ..).mpr (.inr u),(Claim.disjunction_ok ..).mpr (.inr u),
    (Claim.disjunction_ok ..).mpr (.inr (psi_ok.mpr (Compact.pfa_psi pfa)))⟩

theorem firstSmall (f : CHDom.Frame P θ) (h : Realizes P a ℵ₁) :
    Realizes P (X a) ℵ₁ ∧ Realizes P (Z a) ℵ₁ := by
  have g := (CHDom.force_iff f).mp h.1
  exact ⟨⟨(CHDom.force_iff f).mpr (g.left _),h.2⟩,⟨(CHDom.force_iff f).mpr (g.left _),h.2⟩⟩

theorem secondSmall (h : CH.Outcome P b) : Realizes P (Y b) ℵ₁ :=
  ⟨(CHDom.force_iff h.frame).mpr (((CHDom.force_iff h.frame).mp h.alm).left _),h.ch⟩

theorem large (f : Iteration.Outcome P θ κ) (h : Realizes P phi κ) (a b : Claim) :
    Realizes P (X a) κ ∧ Realizes P (Y b) κ := by
  have g := (Boolean.force_iff f).mp h.1
  exact ⟨⟨(Boolean.force_iff f).mpr (g.right _),h.2⟩,⟨(Boolean.force_iff f).mpr (g.right _),h.2⟩⟩

theorem path (h : Local.Achieves P θ κ) (a : Claim) : Realizes P (Z a) κ :=
  ⟨(Boolean.force_iff h.1).mpr (Boolean.Positive.right _
    ((Boolean.force_iff h.1).mp h.2.2.1)),h.2.2.2.2⟩

end
end Neutral.Initial
