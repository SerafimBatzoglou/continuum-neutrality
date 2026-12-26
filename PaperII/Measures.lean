import Neutral.Fresh
import Neutral.OnePower

/-! # The ground hypothesis in terms of ordinary ultrafilters

No inaccessibility assumption on the individual measurables is needed.
-/
namespace PaperII
open Cardinal Continuum Set Filter
noncomputable section

structure Measure (κ : Cardinal.{0}) where
  uncountable : ℵ₀ < κ
  U : Ultrafilter (Index κ)
  free : ∀ i, ({i} : Set (Index κ)) ∉ U
  complete : ∀ {J : Type}, #J < κ → ∀ s : J → Set (Index κ),
    (∀ j, s j ∈ U) → (⋂ j, s j) ∈ U

def Measurable (κ : Cardinal.{0}) := Nonempty (Measure κ)

def Ground (θ : Cardinal.{0}) :=
  θ.IsInaccessible ∧ ∀ ρ < θ, ∃ κ < θ, ρ < κ ∧ Measurable κ

namespace Measure
variable {κ : Cardinal.{0}} (m : Measure κ)

theorem upward {s t : Set (Index κ)} (hs : s ∈ m.U) (h : s ⊆ t) : t ∈ m.U :=
  Filter.mem_of_superset (f := m.U.toFilter) hs h

theorem meet {s t : Set (Index κ)} (hs : s ∈ m.U) (ht : t ∈ m.U) : s ∩ t ∈ m.U :=
  Filter.inter_mem (f := m.U.toFilter) hs ht

theorem inhabited {s : Set (Index κ)} (hs : s ∈ m.U) : s.Nonempty :=
  Filter.nonempty_of_mem (f := m.U.toFilter) hs

theorem uniform {s : Set (Index κ)} (h : s ∈ m.U) : #s = κ := by
  refine le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _)) (le_of_not_gt ?_)
  intro l
  have e := m.complete l (fun j : s => ({j.val} : Set (Index κ))ᶜ)
    (fun j => Ultrafilter.compl_mem_iff_notMem.mpr (m.free _))
  obtain ⟨i,hi,hn⟩ := m.inhabited (m.meet h e)
  exact (mem_iInter.mp hn (⟨i,hi⟩ : s)) rfl

theorem tail (i : Index κ) : Ioi i ∈ m.U := by
  let j : Index κ := Ordinal.ToType.mk ⟨Order.succ i.toOrd.val,
    (isSuccLimit_ord m.uncountable.le).succ_lt i.toOrd.property⟩
  have hj : i < j := by
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    unfold j
    rw [OrderIso.symm_apply_apply]
    exact Order.lt_succ i.toOrd.val
  have sm : #(Iic i) < κ :=
    (mk_le_mk_of_subset (show Iic i ⊆ Iio j from fun _ h => lt_of_le_of_lt h hj)).trans_lt
      (Neutral.Long.past_small j)
  simpa only [compl_Iic] using Ultrafilter.compl_mem_iff_notMem.mpr
    (show Iic i ∉ m.U from fun h => sm.ne (m.uniform h))

include m in
theorem regular : κ ≤ κ.ord.cof := by
  obtain ⟨s,h,sz⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at sz
  by_contra! l
  obtain ⟨i,hi⟩ := m.inhabited (m.complete (sz.trans_lt l)
    (fun j : s => Ioi j.val) (fun _ => m.tail _))
  obtain ⟨j,hj,hij⟩ := h i
  exact hij.not_gt (mem_iInter.mp hi (⟨j,hj⟩ : s))

theorem homogeneous {J : Type} (l : #J < κ) (s : J → Set (Index κ)) :
    {i | ∀ j, i ∈ s j ↔ s j ∈ m.U} ∈ m.U := by
  let X (j : J) := {i | i ∈ s j ↔ s j ∈ m.U}
  have mem (j) : X j ∈ m.U := by
    rcases m.U.mem_or_compl_mem (s j) with hj | hj
    · exact m.upward hj fun _ h => iff_of_true h hj
    exact m.upward hj fun _ h => iff_of_false h (Ultrafilter.compl_mem_iff_notMem.mp hj)
  exact m.upward (m.complete l X mem) fun _ h j => mem_iInter.mp h j

include m in
theorem strong : κ.IsStrongPrelimit := by
  intro ρ l
  by_contra! bound
  have sz : #(Index κ) ≤ #(Set (Index ρ)) := by rw [mk_set,mk_ord_toType,mk_ord_toType]; exact bound
  obtain ⟨e⟩ := (le_def _ _).mp sz
  have h := m.homogeneous ((mk_ord_toType _).trans_lt l)
    (fun j => {i | j ∈ e i})
  obtain ⟨i,hi⟩ := m.inhabited h
  apply m.free i
  apply m.upward h
  intro k hk
  exact e.injective (Set.ext fun j => (hk j).trans (hi j).symm)

include m in
theorem inaccessible : κ.IsInaccessible := ⟨m.uncountable,m.regular,m.strong⟩
end Measure

theorem Ground.source {θ : Cardinal.{0}} (h : Ground θ) : Neutral.Long.Source θ Measurable :=
  ⟨h.1,fun _ u => u.some.inaccessible,h.2⟩

end
end PaperII
