import PaperII.SemiFirst
import PaperII.SemiHistory
import PaperII.Theorems

/-! # The first sentence with CH

The prefix recursion supplies the totality used to resolve the
models before expanding them. The full order is totally proper.
The cardinal and literal conclusions now follow from the actual
construction of the first order. -/
namespace PaperII.Towers.Outer
open HighPath HighPath.Cell Set Neutral.Long Continuum Cardinal
open PaperII.CHFirst
open Neutral.ListStep.Prefix (TotalProper Total)
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} (σ : Source θ Measurable)
  {W : Neutral.Long.Run (Aside.Labels σ)} {B D : Set (Stage θ)}

theorem smaller {L : Book θ} {V : Neutral.Long.Run L} (b : Lower B) (d : Lower D) (h : B ⊂ D)
    (ih : ∀ i ∈ D, TotalAt V (Iio i)) : TotalAt V B := by
  obtain ⟨x,u,v⟩ := not_subset.mp h.2
  obtain ⟨i,⟨m,k⟩,a⟩ := wellFounded_lt.has_min (D \ B) ⟨x,u,v⟩
  have eq : B = Iio i :=
    Subset.antisymm (before_missing b k) fun _ l =>
      Classical.byContradiction fun e => a _ ⟨d _ m l,e⟩ l
  rw [eq]
  exact ih i m

theorem masters (s : Safe (Aside.Allowed (tests σ)) W D) (d : Lower D)
    (ih : ∀ i ∈ D, TotalAt W (Iio i)) :
    Often fun m : Model (Aside.Labels σ) =>
      ∀ p ∈ plans m, ∃ q, Le W D q p ∧
        ∀ E ∈ groups m, Dense W D E → ∃ y ∈ E, y ∈ plans m ∧ Le W D q y := by
  have : Uncountable (Cell (Aside.Labels σ)) :=
    aleph0_lt_mk_iff.mp (((mk_ord_toType θ).symm ▸ σ.inaccessible.aleph0_lt :
      ℵ₀ < #(Stage θ)).trans_le (mk_le_of_injective ti))
  apply solve (first_inputs σ s (fun _ b h => smaller b d h ih)) d (blank _ W)
  exact fun i k => complete_at σ W i (s i k).1 (s i k).2.2.1

theorem all_prior (s : Safe (Aside.Allowed (tests σ)) W D) (d : Lower D) :
    ∀ i ∈ D, TotalAt W (Iio i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro h
    have b := d i h
    exact total_of_often (masters σ (fun j l => s j (b l)) (lower_io i)
      (fun j l => ih j l (b l))) (lower_io i)

theorem preserves : Aside.Preservation (tests σ) := by
  constructor
  · intro W i s
    exact total_of_often (masters σ s (lower_io i) (all_prior σ s (lower_io i))) (lower_io i)
  intro W s
  have d : Lower (univ : Set (Stage θ)) := fun _ _ => subset_univ _
  obtain ⟨g,h⟩ := masters σ s d (all_prior σ s d)
  refine ⟨_,⟨plan,pi⟩,many,g,?_⟩
  intro M c k p u
  obtain ⟨q,l,f⟩ := h _ c k p u
  refine ⟨q,l,?_⟩
  intro E e a
  exact f E e (fun y => by obtain ⟨v,z,b⟩ := a y; exact ⟨v,b,z⟩)

end
end PaperII.Towers.Outer

namespace PaperII
open Neutral.Long

theorem smallP {θ : Cardinal.{0}} (h : Ground θ) : Low θ P := by
  let σ := h.source
  let _ := (CHFirst.order σ).last
  let _ : Nonempty (CHFirst.forcing σ) := ⟨Plan.blank _ _⟩
  obtain ⟨_,_,fr,_,_,y⟩ := CHFirst.result σ (Towers.Outer.preserves σ)
  exact ⟨_,_,_,fr,y⟩

end PaperII
