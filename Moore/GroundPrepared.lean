import Moore.GroundScale

/-!
# Arithmetic retained through a closed preparation

We give Boolean-graph criteria for the hypotheses on θ used by
the ground recursion. The forcing is only required to be countably
closed with the ℵ₂ chain condition. The statement about countable powers
uses a fixed list in the old model, uniformly below every condition.
-/

namespace Moore.Iteration.Ground

open Cardinal Set Continuum
open Continuum.Value (some_at)
open Continuum.StationaryName (RegularIn)
open scoped Classical
noncomputable section

variable {θ : K}

theorem Prepared.of_inaccessible (h : θ.IsInaccessible) : Prepared θ where
  regular := h.isRegular
  large := by rw [← succ_aleph0]; exact h.isSuccLimit.succ_lt h.aleph0_lt
  limit := h.isSuccLimit
  powers := by
    intro ρ lt
    apply lt_of_le_of_lt (power_le_power_right (cantor ρ).le)
    rw [← power_mul]
    exact h.isStrongPrelimit (mul_lt_of_lt h.aleph0_lt.le lt h.aleph0_lt)

variable {P I X : Type} [Preorder P]

theorem decide_all (cl : ShortClosed ℵ₁ P) (small : #I < ℵ₁)
    (f : I → X → Value P) (p : P) (tot : ∀ i, (⨆ x, f i x).atCond p) :
    ∃ q ≤ p, ∃ r : I → X, ∀ i, (f i (r i)).atCond q := by
  obtain ⟨q,le,h⟩ := Preparation.Batch.together ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
    cl small p (fun i q => ∃ x, (f i x).atCond q)
    (fun i => (some_at ..).mp (tot i))
    (fun _ _ _ d yes => yes.imp fun _ m => Value.down _ d m)
  exact ⟨q,le,Classical.axiomOfChoice h⟩

theorem mu_regular_in (cl : ShortClosed ℵ₁ P) : RegularIn ℵ₁ P := by
  intro α ha p f tot one cofinal
  have sm := (mk_toType _).trans_lt (lt_ord.mp ha)
  obtain ⟨q,le,r,dec⟩ := decide_all cl sm f p tot
  have reg : RegularHeight ℵ₁ := ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
  obtain ⟨j,hj⟩ := reg.strict_bound sm r
  obtain ⟨s,ls,i,hs⟩ := (some_at ..).mp (cofinal j) q le
  obtain ⟨t,lt,k,ht⟩ := (some_at ..).mp hs s le_rfl
  have eq := one t (lt.trans (ls.trans le)) i _ _ (Value.down _ (lt.trans ls) (dec i)) ht
  exact (hj i).not_ge (k.property.trans_eq eq.symm)

theorem uncollapsed (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (ℵ_ 2) P) :
    Preparation.Uncollapsed P := by
  intro κ h
  rcases (aleph_one_le_iff.mpr h).eq_or_lt with rfl|lt
  · exact preserved_of_regular (mu_regular_in cl)
  have reg : (ℵ_ 2).IsRegular := by
    rw [← succ_mu]
    exact isRegular_succ aleph0_lt_aleph_one.le
  have inf : ℵ₀ < ℵ_ 2 := by
    rw [← succ_mu]
    exact aleph0_lt_aleph_one.trans (Order.lt_succ _)
  exact preserved_above reg inf cc (succ_mu ▸ Order.succ_le_of_lt lt)

/-- A list of fewer than θ candidates suffices for every countable
sequence in the indicated ground ordinal. A single extension decides
all entries. No functionality premise is needed to select witnesses. -/
def SmallPowers (P : Type) [Preorder P] (θ : K) : Prop :=
  ∀ ρ < θ, ∃ X : Type, #X < θ ∧ ∃ read : X → ℕ → Index ρ,
    ∀ (f : ℕ → Index ρ → Value P) p, (∀ i, (⨆ x, f i x).atCond p) →
      ∃ q ≤ p, ∃ j, ∀ i, (f i (read j i)).atCond q

structure Retained (P : Type) [Preorder P] (θ : K) : Prop where
  cardinals : Preparation.Uncollapsed P
  mu : RegularIn ℵ₁ P
  regular : RegularIn θ P
  large : ℵ₁ < θ
  limit : Order.IsSuccLimit θ
  powers : SmallPowers P θ

theorem Prepared.retained (h : Prepared θ) (cl : ShortClosed ℵ₁ P)
    (cc : ChainCondition (ℵ_ 2) P) : Retained P θ := by
  have le : ℵ_ 2 ≤ θ := by rw [← succ_mu]; exact Order.succ_le_of_lt h.large
  refine ⟨uncollapsed cl cc,mu_regular_in cl,
    reg_of_cc h.regular (aleph0_lt_aleph_one.trans h.large) le cc,h.large,h.limit,?_⟩
  intro ρ lt
  refine ⟨ℕ → Index ρ,?_,id,fun f p tot => decide_all cl (mk_nat.trans_lt aleph0_lt_aleph_one)
    f p tot⟩
  rw [mk_arrow,lift_id,lift_id,mk_nat,mk_ord_toType]
  exact h.powers _ lt

theorem inaccessible_retained (h : θ.IsInaccessible) (cl : ShortClosed ℵ₁ P)
    (cc : ChainCondition (ℵ_ 2) P) : Retained P θ :=
  (Prepared.of_inaccessible h).retained cl cc

end
end Moore.Iteration.Ground

