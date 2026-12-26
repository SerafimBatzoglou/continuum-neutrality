import Neutral.LargePiece
import Neutral.NoNew
import Neutral.Coin
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Linarith
open MeasureTheory Set Cardinal Moore.Branches
open scoped Classical symmDiff
namespace Neutral.Random
noncomputable section
variable {J : Type}

abbrev Cut (J : Type) := Σ s : Finset J, Set (↥s → Bool)

def panel (t : Cut J) : Set (J → Bool) := cylinder (α := fun _ => Bool) t.1 t.2

theorem cut_size (h : #J ≤ ℵ₁) : #(Cut J) ≤ ℵ₁ := by
  have f : #(Finset J) ≤ ℵ₁ := by
    rcases finite_or_infinite J with a|a
    · exact mk_le_aleph0.trans aleph0_lt_aleph_one.le
    exact (mk_finset_of_infinite J).trans_le h
  rw [Cut,mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  apply (mul_le_mul' f _).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
  exact ciSup_le' fun s => mk_le_aleph0.trans aleph0_lt_aleph_one.le

theorem approximate (p : Condition (cube J)) :
    ∃ t : Cut J, 2 * (cube J).real (panel t ∆ p.val) < (cube J).real (panel t) := by
  let C := measurableCylinders (fun _ : J => Bool)
  have ring : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders, fun _ _ => sdiff_mem_measurableCylinders⟩
  have cover : ∃ S : Set (Set (J → Bool)), S.Countable ∧ S ⊆ C ∧ cube J (⋃₀ S)ᶜ = 0 :=
    ⟨{Set.univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  have pos : 0 < (cube J).real p.val / 3 := div_pos p.real_pos (by norm_num)
  obtain ⟨a,b,c⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    ring cover generateFrom_measurableCylinders.symm p.meas (ENNReal.ofReal_pos.mpr pos)
  have m := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr c
  rw [ENNReal.toReal_ofReal pos.le,← measureReal_def] at m
  have sub : p.val ⊆ a ∪ (a ∆ p.val) := by
    rw [symmDiff_def]
    exact fun x hx => or_iff_not_imp_left.mpr fun h => .inr ⟨hx,h⟩
  have u := (measureReal_mono (μ := cube J) sub).trans (measureReal_union_le _ _)
  obtain ⟨s,S,_,rfl⟩ := (mem_measurableCylinders _).mp b
  refine ⟨⟨s,S⟩,?_⟩
  dsimp [panel]
  linarith

theorem linked (h : #J ≤ ℵ₁) : Split.Linked (Condition (cube J)) := by
  obtain ⟨e⟩ := (le_def _ _).mp ((cut_size h).trans level_card.ge)
  choose t b using fun p : Condition (cube J) => approximate p
  refine ⟨fun p => e (t p),?_⟩
  intro p q k
  have m := b p
  rw [e.injective k] at m
  have ok : cube J (p.val ∩ q.val) ≠ 0 := by
    intro z
    have zero : (cube J).real (p.val ∩ q.val) = 0 := by simp [measureReal_def,z]
    let a := panel (t q)
    have sub : a ⊆ (a ∆ p.val) ∪ (a ∆ q.val) ∪ (p.val ∩ q.val) := by
      rw [symmDiff_def,symmDiff_def]
      intro x hx
      by_cases s : x ∈ p.val
      · by_cases u : x ∈ q.val
        · exact .inr ⟨s,u⟩
        exact .inl (.inr (.inl ⟨hx,u⟩))
      exact .inl (.inl (.inl ⟨hx,s⟩))
    have u := (measureReal_mono (μ := cube J) sub).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    dsimp [a] at u
    linarith only [u,m,b q,zero]
  exact ⟨⟨_,p.meas.inter q.meas,ok⟩,inter_subset_left,inter_subset_right⟩

end
end Neutral.Random
