import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Tactic.NormNum
import Neutral.MeasureOrder
open MeasureTheory ProbabilityTheory Set Cardinal
open scoped ENNReal Classical
namespace Neutral.Random
noncomputable section

def half : unitInterval := ⟨1 / 2,by constructor <;> norm_num⟩
def coin : Measure Bool := bernoulliMeasure true false half
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

theorem positive (b : Bool) : 0 < coin {b} := by
  unfold coin
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem half (by simp) (by simp) (by simp), ENNReal.coe_pos]
    change (0 : ℝ) < ↑(unitInterval.toNNReal (unitInterval.symm half))
    rw [unitInterval.coe_toNNReal,unitInterval.coe_symm_eq]
    norm_num [half]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem half (by simp) (by simp) (by simp), ENNReal.coe_pos]
    change (0 : ℝ) < ↑(unitInterval.toNNReal half)
    rw [unitInterval.coe_toNNReal]
    norm_num [half]

abbrev cube (J : Type) := Measure.infinitePi fun _ : J => coin

variable {J : Type}

def pair (i j : J) := {x : J → Bool | x i = true ∧ x j = false}

theorem pair_meas (i j : J) : MeasurableSet (pair i j) :=
  ((measurable_pi_apply (X := fun _ : J => Bool) i) (measurableSet_singleton true)).inter
    ((measurable_pi_apply (X := fun _ : J => Bool) j) (measurableSet_singleton false))

theorem pair_pos {i j : J} (h : i ≠ j) : 0 < cube J (pair i j) := by
  let f : J → Set Bool := fun k => {decide (k = i)}
  have e : pair i j = (↑({i,j} : Finset J) : Set J).pi f := by
    ext x
    simp [pair,f,h.symm]
  rw [e, cube,Measure.infinitePi_pi (fun _ : J => coin) (s := {i,j}) (t := f) (fun _ _ => measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (positive _).ne')

theorem hits {T : Type} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    {A : Set T} (p : MeasurableSet A) (h : 0 < ν A) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν), ∃ n, x n ∈ A := by
  have l : ν Aᶜ < 1 := by
    rw [measure_compl p (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h.ne'
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l)
  refine Filter.Eventually.of_forall fun n => ?_
  have e := Measure.infinitePi_pi (fun _ : ℕ => ν) (s := Finset.range n)
    (t := fun _ => Aᶜ) (fun _ _ => p.compl)
  rw [Finset.prod_const,Finset.card_range] at e
  rw [← e]
  exact measure_mono fun x hx k _ v => hx ⟨k,v⟩

theorem separate {i j : J} (h : i ≠ j) :
    ∀ᵐ x ∂cube (ℕ × J), ∃ n, x (n,i) = true ∧ x (n,j) = false := by
  have p := hits (cube J) (pair_meas _ _) (pair_pos h)
  have e := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : J) => coin)
  change Measure.map _ (cube (ℕ × J)) = Measure.infinitePi (fun _ : ℕ => cube J) at e
  rw [← e] at p
  exact ae_of_ae_map (MeasurableEquiv.curry ℕ J Bool).measurable.aemeasurable p

end
end Neutral.Random
