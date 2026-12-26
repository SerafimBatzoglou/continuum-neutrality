import Neutral.Plain
import Moore.Verified

/-! The universal PFA part of Paper II. The statements refer to actual
matrices. Both implications use the same interpretation of H and ω₁. -/
namespace PaperII
open Moore Moore.Syntax Neutral Neutral.Logic Cardinal
noncomputable section

theorem branchPair : (PhiTree.PFA → Holds Syntax.phi ∧ Holds Syntax.psi) ∧
    (Holds Syntax.phi → Holds Syntax.psi → Cardinal.continuum.{0} = ℵ_ 2) :=
  ⟨fun p => ⟨phi_iff.mpr p.phi, psi_iff.mpr (Neutral.Compact.pfa_psi p)⟩, exact_zfc⟩

theorem pfaForAny (a b : Claim) (h : PhiTree.PFA) :
    Holds (first a).sentence ∧ Holds (second b).sentence :=
  Neutral.Compact.pfa_joint h a b

end
end PaperII
