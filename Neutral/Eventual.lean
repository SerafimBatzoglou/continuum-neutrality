import Neutral.Threshold
/-! If events selected using H occur eventually on E, then their high
threshold tests eventually hold on E, apart from a set of relative
mass at most 1/N in the sense of Low. The required threshold can be
chosen once for a whole countable list of eventual requirements. -/
namespace Neutral.Probability
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {Ω J : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {N : ℕ} {E : Set Ω} {B : J → Set Ω}

def Eventually (P : ℕ → Prop) := ∃ m, ∀ n ≥ m, P n

def fail (a : ℕ → Ω → J) (Y : J → Set Ω) : Set Ω :=
  ⋂ k, ⋃ n ≥ k, ⋃ j, {x | a n x = j} ∩ (Y j)ᶜ

omit m in
theorem fail_iff {a : ℕ → Ω → J} {Y : J → Set Ω} {x : Ω} :
    x ∈ fail a Y ↔ ¬ Eventually (fun n => x ∈ Y (a n x)) := by
  simp [fail,Eventually,mem_iInter,mem_iUnion]

omit m in
theorem fail_meas [Countable J] {a : ℕ → Ω → J} {Y : J → Set Ω}
    (ha : ∀ n j, MeasurableSet[H] {x | a n x = j}) (hy : ∀ j, MeasurableSet[H] (Y j)) :
    MeasurableSet[H] (fail a Y) := by
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun j => (ha n j).inter (hy j).compl

theorem failed_low [Countable J] (hm : H ≤ m)
    (T : ∀ j, Threshold H μ N (B j)) (a : ℕ → Ω → J)
    (ha : ∀ n j, MeasurableSet[H] {x | a n x = j})
    (hits : ∀ x ∈ E, Eventually (fun n => x ∈ B (a n x))) :
    Low H μ N E (fail a (fun j => (T j).yes)) := by
  let E' (k : ℕ) := {x ∈ E | ∀ n ≥ k, x ∈ B (a n x)}
  have mono : Monotone E' := fun _ _ l _ h => ⟨h.1,fun n b => h.2 n (l.trans b)⟩
  have eq : E = ⋃ k, E' k := by
    ext x
    exact ⟨fun h => mem_iUnion.mpr ⟨(hits x h).choose,h,(hits x h).choose_spec⟩,
      fun h => (mem_iUnion.mp h).choose_spec.1⟩
  rw [eq]
  apply Low.increasing mono
  intro k
  let F (n : ℕ) (j : J) := {x | a n x = j} ∩ (T j).yesᶜ
  have meas (n : ℕ) (j : J) : MeasurableSet[H] (F n j) := (ha n j).inter (T j).meas.compl
  have low (n : ℕ) (l : n ≥ k) (j : J) : Low H μ N (E' k) (F n j) := by
    apply (T j).low.localize inter_subset_right
    intro x hx
    exact (show a n x = j from hx.1.1) ▸ hx.2.2 n l
  have all : Low H μ N (E' k) (⋃ n ≥ k, ⋃ j, F n j) :=
    Low.union hm (fun n => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion (meas n))
      (fun n => Low.union hm (fun _ => MeasurableSet.iUnion (meas n))
        (fun l => Low.union hm (meas n) (low n l)))
  exact all.subset (iInter_subset _ k)

theorem eventual_tests [Countable J] [IsFiniteMeasure μ] (hm : H ≤ m)
    (T : ∀ (N : ℕ) j, Threshold H μ N (B j)) (a : ℕ → ℕ → Ω → J)
    (ha : ∀ k n j, MeasurableSet[H] {x | a k n x = j})
    (hits : ∀ k, ∀ x ∈ E, Eventually (fun n => x ∈ B (a k n x))) :
    ∀ᵐ x ∂μ, x ∈ E → ∃ N, ∀ k, Eventually (fun n => x ∈ (T N (a k n x)).yes) := by
  let bad (N) := ⋃ k, fail (a k) (fun j => (T N j).yes)
  have meas (N) : MeasurableSet[H] (bad N) :=
    MeasurableSet.iUnion fun k => fail_meas (ha k) (fun j => (T N j).meas)
  have lo (N) : Low H μ N E (bad N) :=
    Low.union hm (fun k => fail_meas (ha k) (fun j => (T N j).meas))
      (fun k => failed_low hm (T N) (a k) (ha k) (hits k))
  rw [ae_iff]
  apply null_of_bounds
  intro N
  have sub : {x | ¬ (x ∈ E → ∃ N, ∀ k, Eventually (fun n => x ∈ (T N (a k n x)).yes))}
      ⊆ bad N ∩ E := by
    intro x h
    obtain ⟨hx,b⟩ := not_imp.mp h
    obtain ⟨k,u⟩ := not_forall.mp (not_exists.mp b N)
    exact ⟨mem_iUnion.mpr ⟨k,fail_iff.mpr u⟩,hx⟩
  exact (mul_le_mul_right (measure_mono sub) _).trans
    ((lo N _ (meas N) Subset.rfl).trans (measure_mono (subset_univ _)))

end
end Neutral.Probability
