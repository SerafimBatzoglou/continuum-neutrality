import Neutral.MeasureOrder
/-! Local truth on a positive event. Witnesses for countable choices can
be selected on dense refinements, with exceptions taken modulo null sets. -/
namespace Neutral.Random
open Continuum MeasureTheory Set Filter Moore Moore.Reading Compact
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} {p q : Condition μ}

def Holds (p : Condition μ) (P : Ω → Prop) := ∀ᵐ x ∂μ.restrict p.val, P x

def localValue (μ : Measure Ω) (P : Ω → Prop) : B μ :=
  Value.close (fun p : Condition μ => Holds p P)

theorem Holds.down {P : Ω → Prop} (h : Holds p P) (l : q ≤ p) : Holds q P :=
  Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono l le_rfl)) h

theorem Holds.point {P : Ω → Prop} (h : Holds p P) : ∃ x ∈ p.val, P x := by
  by_contra! b
  exact p.no_null (((ae_restrict_iff' p.meas).mp h).mono fun x a k => b x k (a k))

theorem Holds.value {P : Ω → Prop} (h : Holds p P) : (localValue μ P).atCond p :=
  fun q l => ⟨q,le_rfl,h.down l⟩

theorem represents_iff {P : Ω → Prop} {v : B μ} (e : Represents v {x | P x}) :
    v.atCond p ↔ Holds p P := (e.2 p).trans (ae_restrict_iff' p.meas).symm

theorem select {J : Type} [Countable J] {P : J → Ω → Prop}
    (s : ∀ j, NullMeasurableSet {x | P j x} (μ.restrict p.val))
    (h : Holds p (fun x => ∃ j, P j x)) (l : q ≤ p) :
    ∃ r ≤ q, ∃ j, Holds r (P j) := by
  choose T sub mt e using fun i => (s i).exists_measurable_subset_ae_eq
  have cov : ∀ᵐ x ∂μ.restrict p.val, ∃ j, x ∈ T j := by
    have z : ∀ᵐ x ∂μ.restrict p.val, ∀ j, x ∈ T j ↔ P j x := ae_all_iff.mpr e
    filter_upwards [z,h] with x a b
    obtain ⟨j,k⟩ := b
    exact ⟨j,(a j).mpr k⟩
  have u : q.val ≤ᵐ[μ] ⋃₀ range T := by
    filter_upwards [(ae_restrict_iff' p.meas).mp cov] with x v
    intro k
    obtain ⟨j,b⟩ := v ((show q.val ⊆ p.val from l) k)
    exact mem_sUnion.mpr ⟨_,mem_range_self j,b⟩
  obtain ⟨_,⟨j,rfl⟩,v⟩ := q.overlap (countable_range T) u
  let r : Condition μ := ⟨_,q.meas.inter (mt j),v⟩
  exact ⟨r,inter_subset_left,j,(ae_restrict_iff' r.meas).mpr
    (Eventually.of_forall fun _ k => sub j k.2)⟩

theorem value_iff [IsFiniteMeasure μ] {P : Ω → Prop} :
    (localValue μ P).atCond p ↔ Holds p P := by
  refine ⟨?_,Holds.value⟩
  intro h
  obtain ⟨S,l,c,u⟩ := Condition.dense_family {q : Condition μ | q ≤ p ∧ Holds q P}
  have cov : p.val ≤ᵐ[μ] ⋃ q ∈ S, q.val := by
    rw [ae_subset]
    by_contra z
    let r : Condition μ :=
      ⟨_,p.meas.diff (MeasurableSet.biUnion c fun q _ => q.meas),z⟩
    obtain ⟨q,k,t⟩ := h r sdiff_subset
    have b := u q ⟨le_trans k (show r ≤ p from sdiff_subset),t⟩
    exact q.no_null (b.mono fun _ e y => ((show q.val ⊆ r.val from k) y).2 (e y))
  have g : ∀ᵐ x ∂μ, ∀ q ∈ S, x ∈ q.val → P x :=
    (ae_ball_iff c).mpr fun q m => (ae_restrict_iff' q.meas).mp (l m).2
  apply (ae_restrict_iff' p.meas).mpr
  filter_upwards [cov,g] with x v t
  intro k
  obtain ⟨q,m,y⟩ := mem_iUnion₂.mp (v k)
  exact t q m y
end
end Neutral.Random
