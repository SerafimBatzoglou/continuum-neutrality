import Neutral.Forest
import Neutral.Prediction
/-! At each closure point, countably many fixed reals work off a single
null set. We do not assume a common conull set for all closure points. -/
namespace Neutral.Probability.Input
open Moore Moore.Reading MeasureTheory Set
noncomputable section
variable {Ω : Type*} [m : MeasurableSpace Ω] (R : Input Ω) (f : Ω → Writer)
  (μ : Measure Ω) [IsFiniteMeasure μ]

theorem coded (hm : R.full ≤ m) (hf : ∀ i s, MeasurableSet {x | f x i = s}) :
    ∃ b : I → I, ∀ δ, AtLimit δ → (∀ i < δ, b i < δ) → ∃ r : Requests → Word,
      ∀ᵐ x ∂μ, x ∈ ⋃ j, R.Success f δ j →
        ∃ i, Code.Eval (R.C x) (past (R.X x) δ) (r i) (R.X x δ) := by
  obtain ⟨b,hb⟩ := R.listing f μ hm hf
  refine ⟨b,fun δ l h => ?_⟩
  obtain ⟨F,a,k⟩ := hb δ l h
  choose r hr using fun i => ground_code (a i)
  refine ⟨r,?_⟩
  filter_upwards [k] with x hx
  intro success
  obtain ⟨i,e⟩ := hx success
  exact ⟨i,e ▸ hr i x⟩

theorem dependence (hm : R.full ≤ m) (hf : ∀ i s, MeasurableSet {x | f x i = s})
    (read : ∀ r, ∀ᵐ x ∂μ, ∃ a, Direct (R.C x) a r) :
    ∃ b : I → I, ∀ δ, AtLimit δ → (∀ i < δ, b i < δ) →
      ∀ᵐ x ∂μ, x ∈ ⋃ j, R.Success f δ j →
        ∃ a, Output (R.C x) (past (R.X x) δ) a (R.X x δ) := by
  obtain ⟨b,hb⟩ := R.coded f μ hm hf
  refine ⟨b,fun δ l h => ?_⟩
  obtain ⟨r,a⟩ := hb δ l h
  filter_upwards [a,ae_all_iff.mpr (fun i => read (r i))] with x hx hp
  intro success
  obtain ⟨i,e⟩ := hx success
  obtain ⟨p,q⟩ := hp i
  exact ⟨p,r i,q,e⟩

theorem conclusion (hm : R.full ≤ m) (hf : ∀ i s, MeasurableSet {x | f x i = s})
    (read : ∀ r, ∀ᵐ x ∂μ, ∃ a, Direct (R.C x) a r) (i : I) :
    ∃ δ > i, AtLimit δ ∧
      ∀ᵐ x ∂μ, GoodLadder (R.C x) → ∀ z, Prediction (R.C x) (R.X x) (f x) z →
        ∃ a, Output (R.C x) (past (R.X x) δ) a (R.X x δ) := by
  obtain ⟨b,hb⟩ := R.dependence f μ hm hf read
  obtain ⟨δ,hi,lim,h⟩ := above b i
  refine ⟨δ,hi,lim,?_⟩
  filter_upwards [hb δ lim h] with x hx
  exact fun g _ p => hx (R.prediction_success f lim g p)
end
end Neutral.Probability.Input
