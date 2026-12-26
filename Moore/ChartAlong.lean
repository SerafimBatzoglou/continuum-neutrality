import Moore.ChartSetup
import Moore.SiteAlong

/-!
# A single chart for all legal nodes

The carrier and order include even the nodes whose availability
has not yet been decided. The chart uses a fixed ground ladder
in its stage field. Its local reading theorem uses the evaluated
ladders for precisely the tests of the given external condition.
-/
namespace Moore.Coding.Data
open Iteration Traces Ordinal Cardinal Set Reading Game.Forced
open scoped Classical
noncomputable section
universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}
  {M : Data A T θ τ} {i : O} {D : Record τ A}
  {R : Presentation (M.base.language D) i}

def legalSet (M : Data A T θ τ) (D : Record τ A) (i : O) : Set (Set A) :=
  {x | Legal (M.base.language D) (Order.succ i) ⟨Order.succ i,x⟩}

theorem legal_shape {x : Set A} (m : x ∈ legalSet M D i) :
    M.shape (Order.succ i) x := by
  have q : M.shape (Order.succ i) (M.frame.proj x (Order.succ i)) :=
    m.2.2.2.2 _ m.2.2.1
  have sub : x ⊆ M.frame.H (Order.succ i) := m.2.2.2.1
  rw [Frame.proj,inter_eq_self_of_subset_left sub] at q
  exact q

namespace Catalogue
variable (C : Catalogue R) (P : Platform M i (legalSet M D i))
    (empty : M.frame.height ∅ = 0)

def fixedStage := P.stage empty (fun _ : C.J => ladder_exists.choose)
  (fun _ => ladder_exists.choose_spec)

def fixedChart : Chart (M.base.language D) i (C.fixedStage P empty) where
  node := P.body
  injective := fun _ _ nx ny => P.body_inj nx ny
  legal := fun _ nx => P.known nx
  allNodes := fun _ hx => P.body_onto hx.1
  below := fun _ _ nx ny => P.below nx ny
  height := fun _ nx => (P.ht_eq nx).symm
  item := P.level.elem
  level := P.level.mem
  allItems := P.level.onto
  contains := fun _ _ _ => Iff.rfl
  label := ⟨fun j => .inl j.val,fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  named := by
    intro j
    change (D (Order.succ i)).named (.inl j.val)
    rw [C.named]
    exact j.property
  allLabels := by
    rintro (j|z) h
    · change (D (Order.succ i)).named (.inl j) at h
      rw [C.named] at h
      exact ⟨⟨j,h⟩,rfl⟩
    change (D (Order.succ i)).named (.inr z) at h
    rw [C.named] at h
    exact False.elim h

theorem fixedSetup
    (lad : ∀ x ∈ legalSet M D i, ∀ E : C.J → LadderTable, (∀ j, GoodLadder (E j)) →
      Game.Cuts.Ladders (M.cuts i).a (M.cuts i).b (M.node i x) E) :
    (C.fixedChart P empty).Setup R where
  nil := by
    change P.level.elem ⁻¹' P.body ⊥ = ∅
    rw [P.bot,preimage_empty]
  stamp := P.stamp_eq
  along := by
    intro p q
    let J := ⋃ y ∈ (q.nodes : Set P.X), Prod.fst '' (q.tests y : Set (C.J × I))
    have count : J.Countable := q.nodes.finite_toSet.countable.biUnion
      fun y _ => (q.tests y).finite_toSet.countable.image _
    apply (C.along_site p P.facts count (q.nodes.finite_toSet.countable.image P.body)).mono
    rintro G _ ⟨E,good,read⟩
    refine ⟨E,good,?_,?_,?_⟩
    · intro y my ny t mt x nx lt
      have m : t.1 ∈ J := mem_iUnion₂.mpr ⟨y,my,mem_image_of_mem Prod.fst mt⟩
      exact read t.1 m (P.body y) (mem_image_of_mem _ my) (P.known ny) _
        (P.known nx) ((P.below nx ny).mp lt)
    · intro j x y nx lt
      have ny := ne_bot_of_gt lt
      exact P.facts.pair _ (P.known nx) _ (P.known ny) ((P.below nx ny).mp lt) _ (good j)
    exact fun m nm => lad _ (P.known nm) E good

theorem alignedSetup {H : Skolem.Geometry M.order} (a : M.aligned H i)
    (onLevel : ∀ x ∈ legalSet M D i, OnLevel H i x) :
    (C.fixedChart P empty).Setup R := by
  apply C.fixedSetup P empty
  intro x hx E good
  have h := onLevel x hx
  obtain ⟨e,f,g,_,ab,bc⟩ := a
  exact ⟨fun j => h.ladder (good j),fun j => h.row (good j) 0 e (ab.trans bc).le,
    fun j => h.row (good j) 1 f bc.le,fun j => h.row (good j) 2 g le_rfl⟩

end Catalogue
end
end Moore.Coding.Data
