import Moore.CommonLarge
import Moore.GroundPreparation
import Continuum.CardinalSteps

/-!
# Choosing the same target for both preparations

The upper calculation uses GCH only on [θ, κ). Under CH alone there
are unboundedly many choices of regular κ that work simultaneously.
-/

namespace Moore.Common
open Cardinal Continuum Continuum.Large
open Moore.Iteration.Ground (K Prepared)

variable {θ κ ρ : K}

private theorem bounded (reg : κ.IsRegular) (sm : ρ < κ)
    (local_bound : ∀ d < κ, d ^ ρ ≤ κ) : κ ^ ρ ≤ κ := by
  let X := Σ i : Index κ, Index ρ → Set.Iio i
  let f (x : X) (a : Index ρ) := (x.2 a).val
  have onto : Function.Surjective f := by
    intro g
    have nco : ¬IsCofinal (Set.range g) := by
      intro co
      have e := Order.cof_le co
      rw [Ordinal.cof_toType,reg.cof_ord] at e
      exact sm.not_ge (e.trans (mk_range_le.trans_eq (mk_ord_toType _)))
    unfold IsCofinal at nco
    push Not at nco
    obtain ⟨i,h⟩ := nco
    exact ⟨⟨i,fun j => ⟨g j,h _ (Set.mem_range_self _)⟩⟩,rfl⟩
  have small (i : Index κ) : #(Index ρ → Set.Iio i) ≤ κ := by
    rw [mk_arrow,mk_ord_toType,lift_id,lift_id]
    exact local_bound _ (Index.small i)
  have bound := mk_le_of_surjective onto
  rw [mk_arrow,mk_ord_toType,mk_ord_toType,lift_id,lift_id] at bound
  apply bound.trans
  unfold X
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => κ) small).trans
  rw [sum_const,lift_id,lift_id,mk_ord_toType,mul_eq_self reg.aleph0_le]

private theorem short_power (inf : ℵ₀ ≤ θ) (b : ∀ ρ < θ, κ ^ ρ ≤ κ) :
    κ ^< θ = κ := by
  refine le_antisymm (powerlt_le.mpr b) ?_
  simpa using le_powerlt κ (one_lt_aleph0.trans_le inf)

/-- The arithmetic needed at the length of the first iteration. -/
theorem inaccessible_power (h : θ.IsInaccessible) : θ ^< θ = θ := by
  apply short_power h.aleph0_lt.le
  intro ρ lt
  apply bounded h.isRegular lt
  intro d hd
  apply (power_le_power_right (cantor d).le).trans
  rw [← power_mul]
  exact (h.isStrongPrelimit (mul_lt_of_lt h.aleph0_lt.le hd lt)).le

def GCHBetween (θ κ : K) : Prop :=
  ∀ d, θ ≤ d → d < κ → 2 ^ d = Order.succ d

theorem gch_between (gch : Preparation.GCH) (inf : ℵ₀ ≤ θ) : GCHBetween θ κ := by
  intro d le _
  obtain ⟨a,rfl⟩ := mem_range_aleph_iff.mpr (inf.trans le)
  rw [succ_aleph]
  exact gch a

theorem ch (gch : Preparation.GCH) : (2 ^ ℵ₀ : K) = ℵ₁ := by
  simpa using gch 0

private theorem cube {m d : K} (inf : ℵ₀ ≤ m) (hd : d ≤ 2 ^ m) (hr : ρ ≤ m) :
    d ^ ρ ≤ 2 ^ m := by
  apply (power_le_power_right hd).trans
  apply (power_le_power_left (cantor m).ne_zero hr).trans
  rw [← power_mul,mul_eq_self inf]

theorem gch_power (inf : ℵ₀ ≤ θ) (lt : θ < κ) (reg : κ.IsRegular)
    (gch : GCHBetween θ κ) : κ ^< θ = κ := by
  apply short_power inf
  intro ρ sm
  apply bounded reg (sm.trans lt)
  intro d hd
  have l : max θ d < κ := max_lt lt hd
  apply (cube (inf.trans (le_max_left θ d)) ((le_max_right θ d).trans (cantor _).le)
    (sm.le.trans (le_max_left θ d))).trans
  rw [gch _ (le_max_left ..) l]
  exact Order.succ_le_of_lt l

theorem unbounded_power (inf : ℵ₀ ≤ θ) (β : K) :
    ∃ κ : K, θ < κ ∧ β < κ ∧ κ.IsRegular ∧ κ ^< θ = κ := by
  let m := max θ β
  let κ := Order.succ ((2 : K) ^ m)
  have hi : ℵ₀ ≤ m := inf.trans (le_max_left ..)
  have l : m < κ := (cantor m).trans (Order.lt_succ _)
  have reg : κ.IsRegular := isRegular_succ (hi.trans (cantor m).le)
  have a : θ < κ := (le_max_left ..).trans_lt l
  refine ⟨κ,a,(le_max_right ..).trans_lt l,reg,short_power inf ?_⟩
  intro ρ sm
  apply bounded reg (sm.trans a)
  intro d hd
  exact (cube hi (Order.lt_succ_iff.mp hd) (sm.le.trans (le_max_left ..))).trans
    (Order.le_succ _)

/-- Ordinary ground arithmetic. Neither forcing's extension hypotheses
are asserted in this ground. -/
structure Input (θ κ : K) : Prop where
  large : θ.IsInaccessible
  ch : (2 ^ ℵ₀ : K) = ℵ₁
  regular : κ.IsRegular
  lt : θ < κ
  power : κ ^< θ = κ

theorem prescribed (sc : Supercompact θ) (gch : Preparation.GCH) (lt : θ < κ)
    (reg : κ.IsRegular) : Input θ κ :=
  ⟨inaccessible θ sc,ch gch,reg,lt,gch_power sc.1.le lt reg (gch_between gch sc.1.le)⟩

theorem unbounded (sc : Supercompact θ) (c : (2 ^ ℵ₀ : K) = ℵ₁) (β : K) :
    ∃ κ, β < κ ∧ Input θ κ := by
  obtain ⟨κ,l,b,r,p⟩ := unbounded_power sc.1.le β
  exact ⟨κ,b,inaccessible θ sc,c,r,l,p⟩

namespace Input
variable (h : Input θ κ)
include h

theorem mu_lt : ℵ₁ < θ := (Prepared.of_inaccessible h.large).large

theorem two_lt : ℵ_ 2 < θ := succ_mu.symm.trans_lt (h.large.isSuccLimit.succ_lt h.mu_lt)

theorem powers (ρ) (lt : ρ < θ) : κ ^ ρ ≤ κ := (le_powerlt κ lt).trans_eq h.power

theorem mu_power : κ ^ ℵ₁ = κ :=
  (h.powers ℵ₁ h.mu_lt).antisymm (self_le_power _ (one_lt_aleph0.trans aleph0_lt_aleph_one).le)

theorem prepare : Moore.Iteration.Ground.Add.Result θ κ :=
  Moore.Iteration.Ground.Add.prepare h.large h.ch h.lt h.powers

end Input
end Moore.Common
