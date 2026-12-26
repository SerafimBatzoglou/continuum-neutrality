import Moore.Join
import Moore.LookupCode

/-!
Two fixed Π₂ sentences in the membership language with the
constant ω₁. Both implications below start with literal satisfaction.
-/
namespace Moore.Syntax
open Cardinal

def psi : Sentence (Fin 2) (Fin 32) :=
  Decoder.sentence Bounded.LookupCode.check

theorem psi_iff : Holds psi ↔ FixedPsi :=
  Decoder.correct _ Bounded.LookupCode.check_ok

theorem exact_zfc (p : Holds phi) (q : Holds psi) :
    Cardinal.continuum.{0} = ℵ_ 2 :=
  sharp p (psi_iff.mp q)

theorem sharp_pair :
    ∃ (s : Sentence (Fin 2) (Fin 2)) (t : Sentence (Fin 2) (Fin 32)),
      (Holds s → Cardinal.continuum.{0} ≠ ℵ₁) ∧
      (Holds s → Holds t → Cardinal.continuum.{0} = ℵ_ 2) :=
  ⟨phi,psi,phi_not_CH,exact_zfc⟩

end Moore.Syntax

#print axioms Moore.Syntax.sharp_pair
