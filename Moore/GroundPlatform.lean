import Moore.GroundIteration
import Moore.Site

/-!
# Platforms at the concrete successor levels

Each set of available nodes has a small reindexing, with the correct
three cuts and literal ordinal projections. No bound on the number
of labels and no genericity assumption occurs in this step.
-/

namespace Moore.Iteration.Ground

open Moore.Traces Set Cardinal Ordinal Moore.Reading
open Continuum (Index)
open scoped Classical
noncomputable section
variable {θ κ : K} {T : Template}

theorem empty : frame.height ∅ = 0 := by
  apply le_antisymm _ zero_le
  unfold frame
  dsimp only
  apply csSup_le'
  rintro _ ⟨i,⟨_,m⟩,_⟩
  exact m.elim

variable (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    {i : O}

theorem stamp_mem (j : ((data table t).cuts i).c.ToType) :
    (data table t).frame.obj j.toOrd.val ∈ (data table t).frame.H (Order.succ i) :=
  ord_mem.mpr (j.toOrd.property.trans (ord_lt_ord.mpr (c_lt_τ (Order.lt_succ i))))

theorem onLevel {x : Set Object} (hx : (data table t).shape (Order.succ i) x) :
    Coding.Data.OnLevel (geometry table t) i x := hx

variable {D : Coding.Data.Record κ Object}
  (R : Presentation ((data table t).base.language D) i)
  (G : Set (Cond _ R))

theorem facts (ok : Coding.Targets T.key t) :
    Coding.Data.Facts (data table t) i (Coding.Data.activeSet R G) := by
  refine Coding.Data.facts (aligned table t i) ok ?_
  intro x hx
  have l := hx.1
  have q : (data table t).shape (Order.succ i) (frame.proj x (Order.succ i)) :=
    l.2.2.2.2 _ l.2.2.1
  have sub : x ⊆ frame.H (Order.succ i) := l.2.2.2.1
  rw [Frame.proj,inter_eq_self_of_subset_left sub] at q
  exact onLevel table t q

theorem platform (ok : Coding.Targets T.key t) :
    Nonempty (Coding.Data.Platform (data table t) i (Coding.Data.activeSet R G)) := by
  let k := Order.succ i
  have le : ℵ₀ ≤ τ k ^ ℵ₀ :=
    (aleph0_lt_aleph_one.trans (mu_lt k)).le.trans (self_le_power _ one_lt_aleph0.le)
  have pow : (τ k ^ ℵ₀) ^ ℵ₀ ≤ τ k ^ ℵ₀ := by rw [← power_mul,aleph0_mul_aleph0]
  have levels : Lists (τ k ^ ℵ₀) ((data table t).frame.H k) :=
    ⟨Codes k,(codes_size k).le,listH k,(exact_range k).ge⟩
  obtain ⟨L⟩ := Coding.reindex levels
  obtain ⟨N⟩ := Coding.reindex ((levels.countable_sets le pow).smaller
    (show Coding.Data.activeSet R G ⊆ _ from fun _ h => Coding.Data.active_subset G h))
  exact ⟨L,N,facts table t R G ok,stamp_mem table t⟩

end
end Moore.Iteration.Ground
