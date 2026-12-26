import Neutral.Persist
import Mathlib.Probability.Independence.InfinitePi
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

namespace Pull
variable {f : Ξ → Ω}

def push (f : Ξ → Ω) (ν : Measure Ξ) (v : B μ) :=
  event ν (f ⁻¹' (realize v).choose)

omit [IsProbabilityMeasure ν] in
theorem rep (m : MeasurePreserving f ν μ) {v : B μ} {A : Set Ω} (a : Represents v A) :
    Represents (push f ν v) (f ⁻¹' A) := by
  have b := (realize v).choose_spec
  apply (event_rep ν (m.measurable b.1)).change _ (m.measurable a.1)
  have t := (b.eq a).mp rfl
  exact m.quasiMeasurePreserving.ae t

def embedding (m : MeasurePreserving f ν μ) : Embeds μ ν where
  send := push f ν
  order := by
    intro v w
    obtain ⟨A,a⟩ := realize v
    obtain ⟨B,b⟩ := realize w
    rw [(rep m a).le (rep m b),a.le b,ae_subset,ae_subset,← preimage_sdiff,
      m.measure_preimage (a.1.diff b.1).nullMeasurableSet]
  inf := by
    intro v w
    obtain ⟨A,a⟩ := realize v
    obtain ⟨B,b⟩ := realize w
    exact ((rep m (a.inf b)).eq ((rep m a).inf (rep m b))).mpr (by simp)
  compl := by
    intro v
    obtain ⟨A,a⟩ := realize v
    exact ((rep m a.compl).eq (rep m a).compl).mpr (by simp)
  sups := by
    intro I _ V
    choose A a using fun i => realize (V i)
    apply ((rep m (Represents.some a)).eq (Represents.some fun i => rep m (a i))).mpr
    rw [preimage_iUnion]
  mass := by
    intro v A C a b
    exact (m.measureReal_preimage a.1.nullMeasurableSet).symm.trans
      (measureReal_congr (((rep m a).eq b).mp rfl))

variable {I J : Type}
def project (e : I ↪ J) (x : J → Bool) := fun i => x (e i)

theorem preserves (e : I ↪ J) : MeasurePreserving (project e) (cube J) (cube I) :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply (e i),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : J => coin) e.injective⟩

def extend (e : I ↪ J) (x : I → Bool) := Function.extend e x (fun _ => false)

theorem measurable (e : I ↪ J) : Measurable (extend e) := by
  apply Measurable.of_eval
  intro j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simpa only [extend,e.injective.extend_apply] using
      (show Measurable (fun x : I → Bool => x i) from measurable_pi_apply i)
  simp only [extend,Function.extend_apply' _ _ _ h]
  exact measurable_const

end Pull
end
end Neutral.Random
