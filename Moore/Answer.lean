import Moore.DiamondOrder
import Moore.PsiResult
import Moore.SmallPreservation

/-!
# The pair for Moore 14.4

The cardinal implication is independent of the forcing assumptions.
The two forcing clauses are implications over *separate* grounds.
Both refer to the same closed interpretation of the literal sentences.
The order on the first side is ccc. On the second side we additionally
record the identity of the new second uncountable cardinal.
-/

namespace Moore.Answer
open Cardinal Iteration Iteration.Ground
open Continuum (Index Value CCC)
open Continuum.SmallName.Internal (atMost)
open PhiTree.Boolean (closed continuumEq)
open Syntax
open scoped Flypitch bSet
noncomputable section

variable {θ κ : K}

def Realizes {U E : Type} [Fintype U] [Fintype E]
    (s : Sentence U E) (κ : K) (P : Type) [Preorder P] [Nonempty P] : Prop :=
  Fol.boolean_realize_sentence (_root_.V (Value P)) (closed s) = ⊤ ∧
  Fol.boolean_realize_sentence (_root_.V (Value P)) (atMost 2) = ⊥ ∧
  continuumEq P κ = ⊤

def First (s : Sentence (Fin 2) (Fin 2)) (κ : K) : Prop :=
  ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), CCC P ∧ #P ≤ κ ∧ Realizes s κ P

def Second (s : Sentence (Fin 2) (Fin 32)) (θ κ : K) : Prop :=
  ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Outcome P θ κ ∧ Realizes s κ P

theorem first (ma : PhiTree.Martin) (nw : PhiTree.NoWeakKurepa)
    (reg : κ.IsRegular) (lt : ℵ_ 2 < κ) (pow : κ ^ ℵ₁ = κ) :
    First phi κ := by
  obtain ⟨D,inst,proof⟩ := PhiTree.Boolean.first_closed (ma.noSmall nw) reg lt pow
  exact ⟨PhiTree.Full D,inferInstance,inst,proof⟩

theorem second (d : PathFamily.Diamond) (many : κ ≤ 2 ^ (ℵ₁ : K))
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    Second psi θ κ := by
  obtain ⟨T,C,t,sched,ok,ord,_⟩ := PathFamily.diamond_order d many h lt pow
  obtain ⟨U,proof⟩ := PsiBool.Concrete.result C t ok sched.toAssignments h ord.2.1 lt pow
  exact ⟨Cond _ U,inferInstance,inferInstance,proof⟩

open Fol in
theorem no_bound {U E : Type} [Fintype U] [Fintype E] {s : Sentence U E}
    {P : Type} [Preorder P] [Nonempty P] (r : Realizes s κ P) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed s) (atMost 2) : Fol.sentence L_ZFC)) := by
  intro pr
  let p : P := Classical.choice inferInstance
  have a : Continuum.SmallName.Internal.forcedAt p (closed s) :=
    Value.le_cone.mpr (by rw [r.1]; trivial)
  have b := Value.le_cone.mp (Continuum.SmallName.Internal.modus pr a)
  rw [r.2.1] at b
  exact b

/-- The single pair, with no joint hypothesis about the two grounds. -/
theorem moore_14_4 :
    ∃ (s : Sentence (Fin 2) (Fin 2)) (t : Sentence (Fin 2) (Fin 32)),
      (Holds s → Cardinal.continuum.{0} ≠ ℵ₁) ∧
      (Holds s → Holds t → Cardinal.continuum.{0} = ℵ_ 2) ∧
      (PhiTree.Martin → PhiTree.NoWeakKurepa → ∀ κ : K, κ.IsRegular →
        ℵ_ 2 < κ → κ ^ ℵ₁ = κ → First s κ) ∧
      (PathFamily.Diamond → ∀ θ κ : K, κ ≤ 2 ^ (ℵ₁ : K) →
        Prepared θ → θ < κ → (∀ ρ < θ, κ ^ ρ ≤ κ) → Second t θ κ) :=
  ⟨phi,psi,phi_not_CH,exact_zfc,fun ma nw _ => first ma nw,fun d _ _ => second d⟩

end
end Moore.Answer
