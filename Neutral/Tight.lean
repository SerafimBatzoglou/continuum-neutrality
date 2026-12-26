import Neutral.Prediction
/-! Simultaneous finite bounds with a countable increasing exhaustion.
Useful for random names on product spaces of arbitrary index sets. -/
namespace Neutral.Probability
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {Ω J : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [Countable J] (V : J → ℕ → Set Ω)

theorem approximate (meas : ∀ i k, MeasurableSet (V i k)) (mono : ∀ i, Monotone (V i))
    (cover : ∀ i, ∀ᵐ x ∂μ, ∃ k, x ∈ V i k) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ b : J → ℕ, μ {x | ¬ ∀ i, x ∈ V i (b i)} < ε := by
  obtain ⟨r,pos,sum⟩ := ENNReal.exists_pos_sum_of_countable' p.ne' J
  have each (i : J) : ∃ k, μ (V i k)ᶜ ≤ r i := by
    let W := fun k => (V i k)ᶜ
    have t := tendsto_measure_iInter_atTop (μ := μ) (s := W)
      (fun k => (meas i k).compl.nullMeasurableSet)
      (fun _ _ h => compl_subset_compl.mpr (mono i h)) ⟨0,measure_ne_top _ _⟩
    have e : (⋂ k, W k) = {x | ¬ ∃ k, x ∈ V i k} := by ext; simp [W]
    rw [e,ae_iff.mp (cover i)] at t
    exact (ENNReal.tendsto_nhds_zero.mp t (r i) (pos i)).exists
  choose b hb using each
  refine ⟨b,?_⟩
  rw [show {x | ¬ ∀ i, x ∈ V i (b i)} = ⋃ i, (V i (b i))ᶜ by ext; simp]
  exact ((measure_iUnion_le _).trans (tsum_le_tsum hb)).trans_lt sum

theorem tight (meas : ∀ i k, MeasurableSet (V i k)) (mono : ∀ i, Monotone (V i))
    (cover : ∀ i, ∀ᵐ x ∂μ, ∃ k, x ∈ V i k) :
    ∃ b : ℕ → J → ℕ, Monotone b ∧ ∀ᵐ x ∂μ, ∃ j, ∀ i, x ∈ V i (b j i) := by
  choose c hc using fun j : ℕ => approximate μ V meas mono cover
    (show 0 < (j : ℝ≥0∞)⁻¹ from ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j))
  let b (j : ℕ) (i : J) := (Finset.range (j+1)).sup fun k => c k i
  have le (j i) : c j i ≤ b j i :=
    Finset.le_sup (f := fun k => c k i) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  refine ⟨b,fun _ _ h i => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h)),?_⟩
  rw [ae_iff]
  by_contra ne
  obtain ⟨j,l⟩ := ENNReal.exists_inv_nat_lt ne
  refine l.not_ge ((measure_mono ?_).trans (hc j).le)
  intro x hx ok
  exact hx ⟨j,fun i => mono i (le j i) (ok i)⟩
end
end Neutral.Probability
