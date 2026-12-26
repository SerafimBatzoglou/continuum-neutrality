import Neutral.Positions
import Neutral.Cofinality
import Neutral.Preparation
import Neutral.RandomResult

/-! The same arithmetic for both high-target constructions. These are
separate implications in their respective grounds. -/
namespace Neutral.Target
open Cardinal Ordinal Continuum Moore Moore.Iteration
open Moore.Iteration.Ground (Prepared)
noncomputable section
variable {θ κ : K} {P : Type} [Preorder P]

def Effects (P : Type) [Preorder P] (θ : K) : Prop :=
  Indexing P (Final θ.ord) ∧
  (∀ ρ ≥ θ, Preparation.Preserved P ρ) ∧
  (∀ ρ : K, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → CofIn P ρ (finalCof θ ρ))

theorem effects [Nonempty P] (r : Prepared θ) (tr : Local.Traces P)
    (cc : ChainCondition θ P) (s : SecondUncountable P θ) : Effects P θ := by
  have keep : ∀ ρ ≥ θ, Preparation.Preserved P ρ :=
    fun _ l => preserved_above r.regular (aleph0_lt_aleph_one.trans r.large) cc l
  exact ⟨(at_position s keep r.regular r.limit 0).1,keep,
    fun _ inf cf => collapsed tr cc s inf cf⟩

theorem path_result (lt : θ < κ) (r : Ready Unit θ κ) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Effects P θ ∧ Local.Achieves P θ κ := by
  obtain ⟨P,o,n,H⟩ := prepared lt r
  exact ⟨P,o,n,effects (Common.prepared_unit r.retained) H.2.1 H.1.chain H.1.second,H⟩

theorem random_result (h : PhiTree.PFA) (lt : ℵ_ 2 < κ) (r : OmegaList Unit κ) :
    let P := Random.OrderP κ
    Preparation.Uncollapsed P ∧
      (∀ ρ : K, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → CofIn P ρ ρ.ord.cof) ∧
      PhiTree.Boolean.continuumEq P κ = ⊤ ∧ Random.named (Random.prob κ) = ⊤ ∧
      Fol.boolean_realize_sentence (_root_.V (Value P)) (SmallName.Internal.atMost 2) = ⊥ := by
  obtain ⟨cc,_,e,d,b⟩ := Random.result h ((aleph0_le_aleph _).trans lt.le) (unit_power r)
  exact ⟨fun _ l => preserved_above isRegular_aleph_one aleph0_lt_aleph_one
    (ChainCondition.ccc_iff.mpr cc) (aleph_one_le_iff.mpr l),
    fun _ => ccc_keeps cc,e,d,b lt⟩

theorem arithmetic (h : θ.IsInaccessible) (ch : (2 ^ ℵ₀ : K) = ℵ₁)
    (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ) :
    (∀ (P : Type) [Preorder P] [Nonempty P], PhiTree.Proper P → #P ≤ θ →
      ChainCondition θ P → SecondUncountable P θ → Effects P θ ∧ OmegaList P κ) ∧
    (∃ _ : Nonempty (Ground.Add.Poset κ), Ready (Ground.Add.Poset κ) θ κ ∧
      (∀ ρ : K, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → CofIn (Ground.Add.Poset κ) ρ ρ.ord.cof)) := by
  obtain ⟨ne,_,cl,cc,r,_⟩ := prepare h ch lt pow
  exact ⟨fun _ _ _ pr sz chain s =>
    ⟨effects (Prepared.of_inaccessible h) (Local.of_proper pr) chain s,
      (first_power pr sz lt h.aleph0_lt.le pow).1⟩,
    ne,r,fun _ => prep_keeps cl cc⟩

theorem high_labels (h : θ.IsInaccessible) (g : Preparation.GCH)
    (η : O) (big : 2 ≤ η) (cf : (∃ ξ, η = ξ + 1) ∨ ℵ₀ < η.cof) :
    ∃ β, 2 + β = η ∧ Final θ.ord η = label θ β ∧ θ ≤ label θ β ∧
      label θ β ^ ℵ₀ = label θ β := by
  obtain ⟨β,rfl,k⟩ := eta_cases big cf
  refine ⟨β,rfl,shift _ _,?_,label_power h _ (Common.gch_between g h.aleph0_lt.le) k⟩
  exact h.aleph_ord.symm.le.trans (aleph_le_aleph.mpr le_self_add)

end
end Neutral.Target
