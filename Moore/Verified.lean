import Moore.CollapsePFA
import Moore.CommonUnit

/-!
# Endpoints for Moore's Problem 14.4

In each forcing implication the ground axioms are local to that clause.
The implications concerning satisfaction use neither set of axioms.
The hypotheses on target size are allowed to mention the cardinals
in the respective starting universes. The sentences do not.
-/
namespace Moore.Answer
open Syntax Cardinal Iteration Iteration.Ground
open Continuum (Index Value CCC ChainCondition)
open Continuum.Preparation (Preserved)
open Continuum.StationaryName (RegularIn)
open Continuum.SmallName.Internal (atMost)
open PhiTree.Boolean (closed)
open scoped Flypitch bSet
noncomputable section
variable {θ κ : K}

def Target {U E : Type} [Fintype U] [Fintype E] (s : Sentence U E)
    (θ κ : K) : Prop :=
  θ < κ ∧ ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P),
    #P ≤ κ ∧ (∀ ρ ≥ θ, Preserved P ρ) ∧ RegularIn κ P ∧ Realizes s κ P

theorem First.target {s : Sentence (Fin 2) (Fin 2)} (h : First s κ)
    (lt : ℵ_ 2 < κ) (reg : κ.IsRegular) : Target s (ℵ_ 2) κ := by
  obtain ⟨P,inst,ne,cc,sz,e⟩ := h
  have c := Continuum.ChainCondition.ccc_iff.mpr cc
  have l : (ℵ₁ : K) < ℵ_ 2 := aleph_lt_aleph.mpr one_lt_two
  exact ⟨lt,P,inst,ne,sz,fun _ le =>
    preserved_above isRegular_aleph_one aleph0_lt_aleph_one c (l.le.trans le),
    reg_of_cc reg (aleph0_lt_aleph_one.trans (l.trans lt)) (l.trans lt).le c,e⟩

theorem Second.target {t : Sentence (Fin 2) (Fin 32)} (h : Second t θ κ)
    (lt : θ < κ) (reg : κ.IsRegular) : Target t θ κ := by
  obtain ⟨P,inst,ne,o,e⟩ := h
  exact ⟨lt,P,inst,ne,o.size,o.preserves,
    reg_of_cc reg (aleph0_lt_aleph_one.trans (o.second.larger.trans lt)) lt.le o.chain,e⟩

open Fol in
theorem Target.no_proof {U E : Type} [Fintype U] [Fintype E]
    {s : Sentence U E} (h : Target s θ κ) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed s) (atMost 2) : Fol.sentence L_ZFC)) := by
  obtain ⟨_,P,inst,ne,_,_,_,r⟩ := h
  exact no_bound r

/-- A direct check against an accidentally contradictory joint premise. -/
theorem grounds_disjoint (h : PhiTree.PFA) (d : PathFamily.Diamond) : False :=
  h.not_CH.ne d.ch.symm

theorem first_ready (h : PhiTree.PFA) (lt : ℵ_ 2 < κ)
    (reg : RegularIn κ Unit) (names : FunctionList Unit (ℵ_ 2) κ) :
    Target phi (ℵ_ 2) κ := by
  obtain ⟨r,p⟩ := Common.first_unit lt reg names
  exact (h.first r lt p).target lt r

theorem second_ready (lt : θ < κ) (reg : RegularIn κ Unit)
    (r : Retained Unit θ) (names : FunctionList Unit θ κ)
    (d : Add.Diamond Unit) (up : Continuum.Preparation.Enumerates Unit ℵ₁ κ)
    (low : Add.Separate Unit κ) : Target psi θ κ := by
  obtain ⟨h,D,e,p⟩ := Common.second_unit r names d up low
  exact (second D e.ge h lt p).target lt
    (Common.regular_unit (aleph0_lt_aleph_one.trans (h.large.trans lt)).le reg)

/-- A single fixed pair. The assumptions on the first and second
starting grounds appear in separate implications. -/
theorem verified_pair :
    ∃ (s : Sentence (Fin 2) (Fin 2)) (t : Sentence (Fin 2) (Fin 32)),
      (Holds s → Cardinal.continuum.{0} ≠ ℵ₁) ∧
      (Holds s → Holds t → Cardinal.continuum.{0} = ℵ_ 2) ∧
      (PhiTree.PFA → ∀ κ : K, κ.IsRegular → ℵ_ 2 < κ → κ ^ ℵ₁ = κ →
        Target s (ℵ_ 2) κ) ∧
      (PathFamily.Diamond → ∀ θ κ : K, Prepared θ → κ.IsRegular → θ < κ →
        2 ^ (ℵ₁ : K) = κ → κ ^< θ = κ → Target t θ κ) := by
  refine ⟨phi,psi,phi_not_CH,exact_zfc,?_,?_⟩
  · intro h κ reg lt p
    exact (h.first reg lt p).target lt reg
  intro D θ κ h reg lt e p
  exact (second D e.ge h lt (fun _ l => (le_powerlt κ l).trans_eq p)).target lt reg

theorem phi_available (h : PhiTree.PFA) :
    ∃ κ : K, κ.IsRegular ∧ Target phi (ℵ_ 2) κ := by
  obtain ⟨κ,reg,lt,p⟩ := PhiTree.Boolean.has_length
  exact ⟨κ,reg,(h.first reg lt p).target lt reg⟩

end
end Moore.Answer
