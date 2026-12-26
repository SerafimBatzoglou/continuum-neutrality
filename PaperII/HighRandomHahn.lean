import PaperII.HighRandomFibres

/-! # Extending maximization on a countable algebra to its sigma algebra -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

open scoped symmDiff
open MeasurableSpace
section
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : @Measure Ω m} [IsFiniteMeasure μ]
    {A B U : Set Ω} {C : Set (Set Ω)}

def points (μ : @Measure Ω m) (N : ℕ) (A B : Set Ω) :=
  (N:ℝ) * μ.real (A ∩ B) - μ.real B

theorem points_close (μ : @Measure Ω m) [IsFiniteMeasure μ] (N : ℕ) (A B U : Set Ω) :
    points μ N A B ≤ points μ N A U + ((N:ℝ)+1) * μ.real (U ∆ B) := by
  have h : A ∩ B ⊆ (A ∩ U) ∪ (U ∆ B) := by
    intro x e
    by_cases u : x ∈ U
    · exact .inl ⟨e.1,u⟩
    exact .inr (mem_symmDiff.mpr (.inr ⟨e.2,u⟩))
  have l : U ⊆ B ∪ (U ∆ B) := by
    intro x e
    by_cases u : x ∈ B
    · exact .inl u
    exact .inr (mem_symmDiff.mpr (.inl ⟨e,u⟩))
  have i := mul_le_mul_of_nonneg_left
    ((measureReal_mono (μ := μ) h).trans (measureReal_union_le _ _))
    (show (0:ℝ) ≤ N by positivity)
  have b := (measureReal_mono (μ := μ) l).trans (measureReal_union_le _ _)
  unfold points
  linarith only [i,b]

theorem maximum_extend (hm : generateFrom C ≤ m) (a : IsSetAlgebra C)
    (best : ∀ U ∈ C, points μ N A U ≤ points μ N A B)
    (g : MeasurableSet[generateFrom C] U) : points μ N A U ≤ points μ N A B := by
  by_contra! l
  let e := (points μ N A U - points μ N A B) / ((N:ℝ)+1)
  have pos : 0 < e := div_pos (sub_pos.mpr l) (by positivity)
  have cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ μ.trim hm (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr a.univ_mem, by simp⟩
  obtain ⟨V,h,b⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    Ω (generateFrom C) (μ.trim hm) _ C a.isSetRing cov rfl U g _ (ENNReal.ofReal_pos.mpr pos)
  rw [trim_measurableSet_eq hm ((measurableSet_generateFrom h).symmDiff g)] at b
  have d : μ.real (V ∆ U) < e := by
    have z := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr b
    rw [ENNReal.toReal_ofReal pos.le] at z
    exact z
  have v := (lt_div_iff₀' (show 0 < (N:ℝ)+1 by positivity)).mp d
  linarith only [points_close μ N A U V,best V h,v]

theorem points_sum (μ : @Measure Ω m) [IsFiniteMeasure μ] (N : ℕ)
    (a : MeasurableSet A) (u : MeasurableSet U) (l : Disjoint B U) :
    points μ N A (B ∪ U) = points μ N A B + points μ N A U := by
  unfold points
  rw [inter_union_distrib_left,measureReal_union (l.mono inter_subset_right inter_subset_right)
    (a.inter u), measureReal_union l u]
  ring

def makeThreshold (hm : H ≤ m) (a : MeasurableSet A) (b : MeasurableSet[H] B)
    (best : ∀ U, MeasurableSet[H] U → points μ N A U ≤ points μ N A B) :
    @Probability.Threshold Ω m H μ N A where
  yes := B
  meas := b
  high U h sub := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,inter_comm U]
    have z := points_sum (B := B \ U) μ N a (hm _ h) disjoint_sdiff_left
    rw [sdiff_union_of_subset sub] at z
    have y : 0 ≤ points μ N A U := by linarith only [z,best _ (b.diff h)]
    exact sub_nonneg.mp y
  low U h sub := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,inter_comm U]
    have z := points_sum (B := B) μ N a (hm _ h) (disjoint_left.mpr
      fun x k e => sub e k)
    have y : points μ N A U ≤ 0 := by linarith only [z,best _ (b.union h)]
    exact sub_nonpos.mp y

end

variable {A B : Set (JointPoint P X)} {C : Set (Set (JointPoint P X))} {G : Point P}

theorem charge_points {A B : Set (X → Bool)} (r : Random.Represents a A)
    (u : Random.Represents b B) :
    charge N a b = points (Random.cube X) N A B := by
  rw [charge,vol_eq (r.inf u),vol_eq u,points]

def basisSet (C : Set (Set (JointPoint P X))) (G : Point P) :=
  fibre G '' generateSetAlgebra C

omit [Preorder P] in
theorem basisSet_algebra (C : Set (Set (JointPoint P X))) (G : Point P) :
    IsSetAlgebra (basisSet C G) := by
  have a := isSetAlgebra_generateSetAlgebra (𝒜 := C)
  refine ⟨⟨∅,a.empty_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨A,m,rfl⟩
    exact ⟨Aᶜ,a.compl_mem m,rfl⟩
  rintro _ _ ⟨A,m,rfl⟩ ⟨B,n,rfl⟩
  exact ⟨A ∪ B,a.union_mem m n,rfl⟩

@[instance_reducible] def localSpace (C : Set (Set (JointPoint P X))) (G : Point P) :=
  generateFrom (basisSet C G)

omit [Preorder P] in
theorem fibre_mem (G : Point P) (a : A ∈ C) :
    MeasurableSet[localSpace C G] (fibre G A) :=
  measurableSet_generateFrom (mem_image_of_mem _ (self_subset_generateSetAlgebra a))

theorem algebra_draw (h : ∀ A ∈ C, MeasurableSet[earlier t p D α] A)
    (e : A ∈ generateSetAlgebra C) : ∃ v, Prior D α v ∧ Draw t p v A := by
  apply draw_prior
  induction e using generateSetAlgebra_induction with
  | base A k => exact h A k
  | empty => exact @MeasurableSet.empty _ (earlier t p D α)
  | compl A _ k => exact k.compl
  | union A B _ _ k l => exact k.union l

theorem space_le (c : C.Countable) (h : ∀ A ∈ C, MeasurableSet[earlier t p D α] A) :
    ∀ᶠ G in generic p, localSpace C G ≤ (inferInstance : MeasurableSpace (X → Bool)) := by
  have l (A : generateSetAlgebra C) : ∀ᶠ G in generic p, MeasurableSet (fibre G A.val) := by
    obtain ⟨v,_,y⟩ := algebra_draw t h A.property
    exact Filter.Eventually.mono y (fun _ r => r.1)
  have z : Countable (generateSetAlgebra C) := (countable_generateSetAlgebra c).to_subtype
  filter_upwards [eventually_countable_forall.mpr l] with G g
  apply generateFrom_le
  rintro _ ⟨A,a,rfl⟩
  exact g ⟨A,a⟩

theorem hahn (c : C.Countable) (h : ∀ A ∈ C, MeasurableSet[earlier t p D α] A)
    (e : Draw t p E A) (b : Draw t p v B) (s : B ∈ C) (u : Best t D E N p v 0) :
    ∀ᶠ G in generic p, ∃ T : Probability.Threshold (localSpace C G)
      (Random.cube X) N (fibre G A), T.yes = fibre G B := by
  have test (L : generateSetAlgebra C) : ∀ᶠ G in generic p,
      points (Random.cube X) N (fibre G A) (fibre G L.val) ≤
        points (Random.cube X) N (fibre G A) (fibre G B) := by
    obtain ⟨w,m,r⟩ := algebra_draw t h L.property
    filter_upwards [e,b,r,u w m.full] with G i j k d
    rw [← charge_points i k,← charge_points i j]
    rwa [add_zero] at d
  have z : Countable (generateSetAlgebra C) := (countable_generateSetAlgebra c).to_subtype
  filter_upwards [eventually_countable_forall.mpr test,space_le t c h,e] with G g l a
  refine ⟨makeThreshold l a.1 (fibre_mem G s) (fun U y =>
    maximum_extend l (basisSet_algebra C G) ?_ y),rfl⟩
  rintro _ ⟨L,m,rfl⟩
  exact g ⟨L,m⟩

end
end PaperII.HighRandom
