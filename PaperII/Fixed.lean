import PaperII.Start
import PaperII.BCode

/-! # The two fixed sentences and their unconditional ground implications -/
namespace PaperII
open Moore Moore.Syntax Neutral Neutral.Logic Cardinal
noncomputable section

/-- A and B are specified by bounded matrix compilers. -/
def inputs : ALM.Inputs ACode.a BCode.b :=
  ⟨ACode.codes,ACode.psiOne,ACode.agreement,BCode.prop23⟩

def P : Claim := first ACode.a
def Q : Claim := second BCode.b

theorem pfa (h : PhiTree.PFA) : Holds P.sentence ∧ Holds Q.sentence :=
  pfaForAny _ _ h

theorem determine : Holds P.sentence → Holds Q.sentence → Cardinal.continuum.{0} = ℵ_ 2 :=
  ALM.pair inputs

theorem fixed :
    (PhiTree.PFA → Holds P.sentence ∧ Holds Q.sentence) ∧
    (Holds P.sentence → Holds Q.sentence → Cardinal.continuum.{0} = ℵ_ 2) :=
  ⟨pfa,determine⟩

theorem ground : ∃ p q : Claim,
    (PhiTree.PFA → Holds p.sentence ∧ Holds q.sentence) ∧
    (Holds p.sentence → Holds q.sentence → Cardinal.continuum.{0} = ℵ_ 2) :=
  ⟨P,Q,fixed⟩

end
end PaperII
