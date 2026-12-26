import Moore.RelativeInduction

/-!
Ground induction with the catalogues chosen in the recursion defining
the signals. Each stage uses the lower chain condition to obtain a
presentation before any application of the master argument.
-/
namespace Moore.Relative
open Set Traces Iteration
open Continuum (Index)
open Cardinal
noncomputable section

universe u
variable {A : Type u} {θ κ : Cardinal.{0}} {T : Template}
  {M : Coding.Data A T θ κ} {G : Skolem.Geometry M.order} {i : O}

/-- Local implication for each presentation used in the actual
catalogue. No ground filter or big-world interpretation is assumed. -/
def AtStage (M : Coding.Data A T θ κ) (G : Skolem.Geometry M.order) (i : O) :=
  ∀ (R : Presentation M.order i) (b : Books (Cond _ R) (Index κ)),
    M.record (Order.succ i) = M.signal i M.record R b →
    Base G i → Rules M.table (fun j => j.toOrd.val) G R

theorem from_books (bounds : M.Bounds)
    (scheduled : M.table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (step : ∀ i < θ.ord, AtStage M G i) :
    ∀ α ≤ θ.ord, Base G α ∧ Future.Keeps M.table (fun j => j.toOrd.val) M.order α := by
  refine simultaneous M.persistent scheduled ?_
  intro i hi start
  obtain ⟨R,b,eq⟩ := bounds.books hi (bounds.chain.1 i hi)
  exact ⟨R,step i hi R b eq start⟩

/-- The same argument for general nonempty front factors suffices.
Unit and the actual later products have canonical witnesses to
nonemptiness up to irrelevant choices of nodes. -/
theorem rule_of_general {R : Presentation M.order i}
    (roots : ∀ t k n d, Nonempty ↥(T.along (M.table.paths t k) n d))
    (h : ∀ (U : Type) [Preorder U] [Nonempty U], Local M.table G R U) :
    Rules M.table (fun j => j.toOrd.val) G R := by
  refine ⟨h Unit,?_⟩
  intro u _
  let _ : Nonempty (M.table.product u) := ⟨fun j => ⟨Classical.choice (roots _ _ _ _)⟩⟩
  exact h _

end
end Moore.Relative

namespace Moore.Iteration.Ground
open Moore.Traces Cardinal Ordinal Moore.Relative
open Continuum (Index)
noncomputable section

variable {θ κ : K} {T : Template}

theorem of_local (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    (b : (data table t).Bounds)
    (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (step : ∀ i < θ.ord, AtStage (data table t) (geometry table t) i) :
    ProductsAndOrder table t ∧
      ∀ α ≤ θ.ord, Base (geometry table t) α ∧
        Future.ForceAll table (fun j => j.toOrd.val) (data table t).order α := by
  have done := from_books b scheduled step
  have models := (done θ.ord le_rfl).1.rich
  obtain ⟨U,out,⟨z⟩⟩ := b.construct models
  exact ⟨⟨fun α ha => (done α ha).2,models,U,out,⟨z⟩,⟨z.store b models⟩⟩,
    fun α ha => ⟨(done α ha).1,(done α ha).2.force⟩⟩

theorem products_of_local (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)
    (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)
    (step : ∀ i < θ.ord, AtStage (data table t) (geometry table t) i) :
    ProductsAndOrder table t :=
  (of_local table t (bounds table t h lt pow) scheduled step).1

end
end Moore.Iteration.Ground
