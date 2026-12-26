import PaperII.TowerUpgrade
import PaperII.TowerMix
import PaperII.CHSecondSteps

/-! # The second sentence with CH

One uniform tower extension inside each prefix, together with the
common lift, suffices for totality. This discharges the last
preservation hypothesis in the construction for Q. -/
namespace PaperII.Small
open Set Neutral.Long HighPath HighPath.Cell Towers Continuum Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L} {D : Set (Stage θ)}

theorem many_cells (h : ℵ₀ < θ) (L : Book θ) : Uncountable (Cell L) :=
  aleph0_lt_mk_iff.mp (((mk_ord_toType θ).symm ▸ h : ℵ₀ < #(Stage θ)).trans_le
    (mk_le_of_injective (ti (L := L))))

theorem zero (W : Run L) : Often fun m => ∀ p, ordinary W m ∅ p := by
  refine (closed W).mono ?_
  intro m cl p D k d r _
  obtain ⟨y,h,_⟩ := d p
  obtain ⟨z,u,g⟩ := cl.reflect _ k ⟨y,h⟩
  exact ⟨z,u,g,r,Le.self _ _ _,fun _ l => (notMem_empty _ l).elim⟩

theorem preserve [Uncountable (Cell L)] (s : Safe (Allowed (test L)) W D)
    (b : Lower D) : @Neutral.ListStep.Prefix.Total (Plan L D) (W.order D) := by
  have c : Coded W D := fun i h => (s i h).2.2.2
  have y : ∀ i ∈ D, TowerStep (W.before i) (W i) := fun i h => (s i h).2.2.1
  apply Towers.total c.valid b
    (tower_upgrade c ordinary_down (individual c y) (fun i h => ordinary_step c h (y i h)))
    (zero W)
  intro i k
  apply project_common (s i k).1 (s i k).2.1
  exact (linked i).mono fun _ l _ m => before_generic l m

theorem preservation (h : ℵ₀ < θ) (L : Book θ) : Preservation (test L) := by
  have := many_cells h L
  exact ⟨fun _ i s => preserve s (lower_io i),fun _ s => preserve s (fun _ _ => subset_univ _)⟩

end
end PaperII.Small

namespace PaperII

theorem smallQ {θ : Cardinal.{0}} (h : θ.IsInaccessible) : Low θ Q :=
  Small.low h (Small.preservation h.aleph0_lt _)

end PaperII
