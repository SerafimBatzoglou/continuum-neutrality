import Neutral.Persist
/-! A total coding of random events by sequences of finite
cylinders. There is no validity predicate on infinite codes. -/
namespace Neutral.Random
open MeasureTheory Set Filter Cardinal Moore.PhiTree Moore.Branches
open scoped ENNReal Classical symmDiff
noncomputable section
variable {J : Type}

def fromCuts (t : ℕ → Cut J) : B (cube J) :=
  ⨆ n : ℕ, ⨅ k : Ici n, event (cube J) (panel (t k.val))

theorem panel_meas (t : Cut J) : MeasurableSet (panel t) :=
  MeasurableSet.of_mem_measurableCylinders
    (cylinder_mem_measurableCylinders (α := fun _ => Bool) _ _ (Set.to_countable _).measurableSet)

theorem from_rep (t : ℕ → Cut J) :
    Represents (fromCuts t) (⋃ n : ℕ, ⋂ k : Ici n, panel (t k.val)) :=
  Represents.some fun _ => Represents.all fun _ => event_rep _ (panel_meas _)

theorem some_panel {A : Set (J → Bool)} (m : MeasurableSet A) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ t : Cut J, cube J (panel t ∆ A) < ε := by
  let C := measurableCylinders (fun _ : J => Bool)
  have ring : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders, fun _ _ => sdiff_mem_measurableCylinders⟩
  have cover : ∃ S : Set (Set (J → Bool)), S.Countable ∧ S ⊆ C ∧ cube J (⋃₀ S)ᶜ = 0 :=
    ⟨{Set.univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨a,b,c⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    ring cover generateFrom_measurableCylinders.symm m pos
  obtain ⟨s,S,_,rfl⟩ := (mem_measurableCylinders _).mp b
  exact ⟨⟨s,S⟩,c⟩

theorem cut_onto (v : B (cube J)) : ∃ t, fromCuts t = v := by
  obtain ⟨A,a⟩ := realize v
  let r : ℝ≥0∞ := 1/2
  have pos : 0 < r := by unfold r; norm_num
  have low : r < 1 := by unfold r; norm_num
  choose t h using fun n : ℕ => some_panel a.1 (pos_iff_ne_zero.mpr (pow_ne_zero n pos.ne'))
  have fin : ∑' n, cube J (panel (t n) ∆ A) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (g := fun n => r ^ n) fun n => (h n).le)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt low).ne'
  refine ⟨t,((from_rep t).eq a).mpr ?_⟩
  filter_upwards [ae_eventually_notMem fin] with x e
  obtain ⟨n,l⟩ := eventually_atTop.mp e
  constructor
  · intro b
    obtain ⟨i,u⟩ := mem_iUnion.mp b
    by_contra z
    exact l (max n i) (le_max_left ..) (.inl ⟨mem_iInter.mp u ⟨_,le_max_right n i⟩,z⟩)
  intro b
  exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun k =>
    Classical.byContradiction fun z => l _ k.property (.inr ⟨b,z⟩)⟩

end
end Neutral.Random
