import Neutral.LineScan
import Neutral.DGate

/-! Pass from the scan graphs to the literal first conjunct of the D witness. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Ordinal
open Continuum (Value)
noncomputable section
variable {P : Type} [Preorder P] {p : P}
  {T : Iteration.Table P} {a b c δ : O} {X : Data P}

def fields (G Z : Data P) (i : ℕ) : Grid P :=
  if 25 ≤ i then Z i else G i

def CutsAt (p : P) (X : Data P) (T : Iteration.Table P) : Prop :=
  ∀ d n x : O, d < ω₁ → n < ω → x < ω₁ →
    Stable p (X 5 [d,n,x]) (comparisons T d n x)

def adjust (G X : Data P) (i : ℕ) : Grid P :=
  if i = 5 then X i else G i

set_option maxRecDepth 4800
set_option maxHeartbeats 3500000
theorem stable (s : CutsAt p X T) {A : Type} (R : Line P A a b c T) :
    Stable p (Line.directLimits (adjust R.full X) a b c) (Line.directLimits R.full a b c) := by
  have e : Match p (adjust R.full X) R.full :=
    ⟨s,fun _ _ => Stable.refl _ _,fun i h _ => ite_eq_right h⟩
  exact e.eval (t := DirectSyntax.limits) (v := values a b c)
    (d := fun _ => 2) (by rfl) ⟨rfl,rfl,by simp,by simp⟩

set_option maxHeartbeats 2400000 in
theorem reading {A : Type} (R : Line P A a b c T)
    (h : Iteration.Ladder T) (s : CutsAt p X T) (l : p ≤ R.base)
    (ha : ω₁ < a) (ab : a < b) (bc : b < c) (Z : Data P) (t : Tags) (δ : O) :
    (eval (fill X (fields R.full Z)) (nums t a b c δ) DirectSyntax.reading).atCond p := by
  have e := (stable s R _ le_rfl).mpr (R.limits_at h p l)
  exact ⟨⟨trivial,trivial,trivial,ha,ab,bc⟩,R.filtration_at p,e⟩

end
end Neutral.DBool
