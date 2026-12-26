import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-! A Hahn decomposition at threshold 1/N substitutes for choosing
a version of each conditional expectation. All tests are in the raw
sub-σ-algebra. Countable unions in the last argument are essential. -/
namespace Neutral.Probability
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {Ω : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : @Measure Ω m} {N : ℕ} {E A B : Set Ω}

def Low (H : MeasurableSpace Ω) (μ : @Measure Ω m) (N : ℕ) (E A : Set Ω) : Prop :=
  ∀ B, MeasurableSet[H] B → B ⊆ A → (N : ℝ≥0∞) * μ (B ∩ E) ≤ μ B

structure Threshold (H : MeasurableSpace Ω) (μ : @Measure Ω m) (N : ℕ) (E : Set Ω) where
  yes : Set Ω
  meas : MeasurableSet[H] yes
  high : ∀ B, MeasurableSet[H] B → B ⊆ yes → μ B ≤ (N : ℝ≥0∞) * μ (B ∩ E)
  low : Low (m := m) H μ N E yesᶜ

theorem threshold [IsFiniteMeasure μ] (hm : H ≤ m) (N : ℕ) (E : Set Ω) :
    Nonempty (Threshold H μ N E) := by
  let ν := (N : ℝ≥0∞) • (μ.restrict E).trim hm
  have fin : @IsFiniteMeasure Ω H ν := by
    constructor
    simp only [ν,smul_apply,smul_eq_mul]
    rw [trim_measurableSet_eq hm (MeasurableSet.univ)]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  obtain ⟨A,hA,high,low⟩ := @hahn_decomposition Ω H ν (μ.trim hm) fin inferInstance
  have eq (B) (hB : MeasurableSet[H] B) : ν B = (N : ℝ≥0∞) * μ (B ∩ E) := by
    rw [show ν = _ from rfl,smul_apply,smul_eq_mul,trim_measurableSet_eq hm hB,
      Measure.restrict_apply (hm _ hB)]
  refine ⟨⟨A,hA,?_,?_⟩⟩
  · intro B b hb
    rw [←eq _ b,← trim_measurableSet_eq (μ := μ) hm b]
    exact high B b hb
  · intro B b hb
    rw [←eq _ b,← trim_measurableSet_eq (μ := μ) hm b]
    exact low B b hb

theorem Low.subset (h : Low H μ N E A) (s : B ⊆ A) : Low H μ N E B :=
  fun x hx u => h x hx (u.trans s)

theorem Low.localize {F : Set Ω} (h : Low H μ N E A) (sub : B ⊆ A)
    (hit : B ∩ F ⊆ E) : Low H μ N F B := by
  intro U hu u
  exact (mul_le_mul_right (measure_mono (show U ∩ F ⊆ U ∩ E from fun _ x =>
    ⟨x.1,hit ⟨u x.1,x.2⟩⟩)) _).trans (h U hu (u.trans sub))

theorem Low.seq (hm : H ≤ m) {A : ℕ → Set Ω} (meas : ∀ i, MeasurableSet[H] (A i))
    (h : ∀ i, Low H μ N E (A i)) : Low H μ N E (⋃ i, A i) := by
  intro B hb sub
  let V (i) := B ∩ A i
  have he : B = ⋃ i, disjointed V i := by
    rw [iUnion_disjointed]
    exact (inter_eq_self_of_subset_left sub).symm.trans (inter_iUnion _ _)
  have hs (i) : MeasurableSet[H] (disjointed V i) :=
    MeasurableSet.disjointed (fun j => hb.inter (meas j)) i
  rw [he,iUnion_inter,measure_iUnion (disjoint_disjointed V) (fun i => hm _ (hs i))]
  apply (mul_le_mul_right (measure_iUnion_le _) _).trans
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun i => h i _ (hs i) ((disjointed_subset V i).trans inter_subset_right))

theorem Low.union {J : Sort*} [Countable J] (hm : H ≤ m) {A : J → Set Ω}
    (meas : ∀ i, MeasurableSet[H] (A i))
    (h : ∀ i, Low H μ N E (A i)) : Low H μ N E (⋃ i, A i) := by
  cases isEmpty_or_nonempty J with
  | inl he =>
    intro B _ sub
    have b := Set.eq_empty_of_subset_empty (show B ⊆ ∅ by simpa using sub)
    simp [b]
  | inr hn =>
    obtain ⟨f,e⟩ := exists_surjective_nat J
    rw [← e.iUnion_comp A]
    exact Low.seq hm (fun i => meas _) (fun i => h _)

theorem Low.increasing {E : ℕ → Set Ω} (mono : Monotone E) (h : ∀ i, Low H μ N (E i) A) :
    Low H μ N (⋃ i, E i) A := by
  intro B b u
  have l : Monotone (fun i => B ∩ E i) := fun _ _ e => inter_subset_inter_right _ (mono e)
  rw [inter_iUnion,l.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le fun i => h i B b u

theorem null_of_bounds [IsFiniteMeasure μ] (h : ∀ n : ℕ, (n : ℝ≥0∞) * μ E ≤ μ univ) :
    μ E = 0 := by
  by_contra ne
  have pos := ENNReal.toReal_pos ne (measure_ne_top μ E)
  obtain ⟨n,hn⟩ := exists_nat_gt ((μ univ).toReal / (μ E).toReal)
  have a := ENNReal.toReal_mono (measure_ne_top μ _) (h n)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at a
  exact ((div_lt_iff₀ pos).mp hn).not_ge a

end
end Neutral.Probability
