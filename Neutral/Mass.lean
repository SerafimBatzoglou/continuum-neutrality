import Neutral.Component
namespace Neutral.Random
open MeasureTheory Filter Set Moore.PhiTree Moore.Branches
open scoped Classical ENNReal
noncomputable section
variable {J : Type}
abbrev Event (J : Type) := B (cube J)

def weight (v : Event J) := cube J (realize v).choose

theorem weight_eq {v : Event J} {A} (r : Represents v A) : weight v = cube J A :=
  measure_congr (((realize v).choose_spec.eq r).mp rfl)

theorem weight_mono : Monotone (weight (J := J)) :=
  fun a b l => measure_mono_ae (((realize a).choose_spec.le (realize b).choose_spec).mp l)

theorem compare (a b : Event J) : a ≤ b ↔ weight a ≤ weight (a ⊓ b) := by
  refine ⟨fun l => weight_mono (inf_eq_left.mpr l).ge, fun h => ?_⟩
  obtain ⟨A,m⟩ := realize a
  obtain ⟨B,n⟩ := realize b
  rw [weight_eq m,weight_eq (m.inf n)] at h
  have e := ae_eq_of_subset_of_measure_ge inter_subset_left h
    (m.inf n).1.nullMeasurableSet (measure_ne_top _ _)
  exact inf_eq_left.mp (((m.inf n).eq m).mpr e)

variable {I : Type}
def finiteBound (V : I → Event J) := ⨆ s : Finset I, weight (⨆ i : s, V i.val)

theorem finiteBound_eq (V : I → Event J) : weight (⨆ i, V i) = finiteBound V := by
  refine le_antisymm ?_ (iSup_le fun s => weight_mono (iSup_le fun i => le_iSup V i.val))
  obtain ⟨S,c,e⟩ := countable_join V
  have := c.to_subtype
  choose E r using fun i : S => realize (V i)
  let D (s : Finset S) := ⋃ i : s, E i.val
  have h : Monotone D := by
    intro s t l
    exact iUnion_subset fun i => subset_iUnion (fun j : t => E j.val) ⟨i.val,l i.property⟩
  have u : (⋃ i, E i) = ⋃ s, D s := by
    refine Subset.antisymm (iUnion_subset fun i => ?_)
      (iUnion_subset fun _ => iUnion_subset fun i => subset_iUnion E i.val)
    apply subset_iUnion_of_subset {i}
    exact subset_iUnion (fun j : ({i} : Finset S) => E j.val) ⟨i,Finset.mem_singleton_self i⟩
  rw [e,weight_eq (Represents.some r),u,h.directed_le.measure_iUnion]
  apply iSup_le
  intro s
  apply le_iSup_of_le (s.image Subtype.val)
  rw [← weight_eq (Represents.some (fun i : s => r i.val))]
  apply weight_mono
  exact iSup_le fun i => le_iSup (fun k : s.image Subtype.val => V k.val)
    ⟨_,Finset.mem_image_of_mem _ i.property⟩

theorem compare_join (a : Event J) (V : I → Event J) :
    a ≤ ⨆ i, V i ↔ weight a ≤ finiteBound fun i => a ⊓ V i := by
  rw [compare,inf_iSup_eq,finiteBound_eq]

end
end Neutral.Random
