import PaperII.HighPathOld
import PaperII.HighPathFresh

/-!
# A complete step for a tree on the trivial cube

First add a large Cohen family, then list all old path names by
a countable collapse, then specialize the remaining nodes.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

open Cardinal
variable {ρ : K} {D : Type}

theorem shelf_small (r : Weak.Room ρ) (s : #P < ρ) (T : Input P) : #(Shelf T) < ρ := by
  have p : #Prop < ρ := (lt_aleph0_of_finite _).trans r.lower
  exact (mk_subtype_le _).trans_lt (r.prod s (r.arrow s (r.arrow (nodes_small.trans_lt r.high) p)))

theorem piece_small (r : Weak.Room ρ) : #Piece < ρ := by
  apply lt_of_le_of_lt _ (r.sets (labels_small.trans_lt r.high))
  exact mk_le_of_injective (f := fun F : Piece => (F : Set Label)) (fun _ _ h => Finset.coe_injective h)

def AnswersTree (T : Input P) (B : Procedure P ρ D) :=
  let _ := B.action.order
  Solved (pull B.action.projection T)

theorem stage {κ : K} (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (s : SplitReady P κ) (v : TreeLaw T) :
    ∃ B : Procedure P ρ D, AnswersTree T B := by
  have t := Neutral.Local.of_proper o.proper
  let X := Option (Shelf T)
  let C := Procedure.collapse r o d (r.opt (shelf_small r o.small T))
  let _ := C.action.order
  have k := C.fits r o
  have neat : C.action.Closed := Drop.closed t
  have i : Uncountable (Index ℵ₁) :=
    aleph0_lt_mk_iff.mp ((mk_ord_toType ℵ₁).symm ▸ aleph0_lt_aleph_one)
  have surj : Iteration.Surjects (P × C.alphabet) (Index ℵ₁) X := by
    let _ := (Drop.block P (Index ℵ₁) (Option (D ⊕ X))).order
    apply shrink (Drop.surjects (I := Index ℵ₁) (X := Option (D ⊕ X)))
    exact mk_le_of_injective (f := fun x : X => some (Sum.inr x : D ⊕ X))
      (fun _ _ e => Sum.inr.inj (Option.some.inj e))
  obtain ⟨W,l⟩ := lists v neat t s surj
  have h := (pulled C.action.projection T).tree v
  let H := action h l
  let _ := H.order
  let B := C.append r H (Named.size r k.small (piece_small r))
    (good (cc (Neutral.Local.of_proper k.proper) h l))
  let _ := B.action.order
  let π : Projection (P × B.alphabet) ((P × C.alphabet) × Mix.Name (P × C.alphabet) Piece) :=
    ⟨fun x => ((x.1,x.2.1),x.2.2),fun _ _ l => l,fun _ y u => ⟨(y.1.1,y.1.2,y.2),u,le_rfl⟩⟩
  exact ⟨B,(pulled π _).solved (serves h l)⟩

theorem exists_step [Nonempty P] (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (T : Input P) :
    ∃ B : Procedure P ρ D, HighPath.live B.action ∧ (TreeLaw T → AnswersTree T B) := by
  let A := add P (large P)
  let _ := A.order
  have fit := add_fits r o
  have n : 0 < #(Index (large P)) := by
    rw [mk_ord_toType]
    exact (aleph0_pos.trans aleph0_lt_aleph_one).trans (large_left _)
  have f := HighPath.live.cohen P _ (Classical.choice (Cardinal.mk_ne_zero_iff.mp n.ne'))
  by_cases v : TreeLaw T
  · obtain ⟨H,e⟩ := stage r fit d add_ready ((pulled A.projection T).tree v)
    let _ := H.action.order
    let B := Procedure.prepend r A (Named.size r o.small (cohen_size r (large_lt r o.small)))
      (cohen _ _ _) H
    let _ := B.action.order
    let π : Projection (P × B.alphabet) ((P × _) × H.alphabet) :=
      ⟨fun x => ((x.1,x.2.1),x.2.2),fun _ _ l => l,
        fun _ y u => ⟨(y.1.1,y.1.2,y.2),u,le_rfl⟩⟩
    exact ⟨B,f.comp H.action,fun _ => (pulled π _).solved e⟩
  exact ⟨_,HighPath.live.random r o d (tables_small r fit),fun h => (v h).elim⟩

end Forest

end
end PaperII.HighPath
