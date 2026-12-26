import PaperII.HighSecondCC

/-! # One chart for all legal nodes at an actual successor

Use only the geometry of the ground platform. The empty template below
supplies no trees, paths, or predictions. The target word in the actual
reading theorem is obtained from a stronger first block.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

namespace Layout

def blank : Template where
  domain := ∅
  tree := ⟨fun _ => first,fun _ _ => True,fun _ => trivial,fun _ _ => trivial,
    fun _ => le_rfl,fun x => (show False from x.property).elim,
    fun {x _ _} => (show False from x.property).elim⟩
  stored _ _ _ := ∅
  edge _ _ _ _ _ := False

theorem zeroIndex (x : Index 0) : False := by
  have h := x.toOrd.property
  simp at h

def blankTable : Mixed.Block.Table blank (Index 0) (Index ℵ₁) where
  stage _ := Ordinal.ToType.mk ⟨0,by simp; exact Ordinal.omega_pos 1⟩
  paths _ j := (zeroIndex j).elim
  sides _ j := (zeroIndex j).elim

def words := (Coding.targets blank.key).choose
theorem correct : Coding.Targets blank.key words := (Coding.targets _).choose_spec
def plan : Coding.Data.Record 0 Object := fun _ => Skeleton.empty
def grid (i : O) := legalPlatform blankTable words plan i correct

variable {x : Set Object} {K : Key} {t : O → Word}

theorem presents (ok : Coding.Targets K t)
    (m : x ∈ Coding.Data.legalSet (data blankTable words) plan i)
    (C : LadderTable) :
    Presents (oscillation C (cuts i).a (cuts i).b (cuts i).c (cuts i).hc)
      (point i x) (t (frame.height x)) K := by
  let M := data blankTable words
  have h := (grid i).facts
  have good := Check.chart_ok (cuts i).a (cuts i).b
    (M.node_count i (h.small x m)) (h.initial x m).2
  apply (Check.present_iff good).mp
  simp only [Check.chart]
  rw [show otp (M.node i x) (Ordinal.omega 1) = _ from (h.initial x m).1]
  exact ok _ (h.height x m) (h.limit x m)

theorem ladders (m : x ∈ Coding.Data.legalSet (data blankTable words) plan i)
    {J : Type} {E : J → LadderTable} (good : ∀ j, GoodLadder (E j)) :
    Game.Cuts.Ladders (cuts i).a (cuts i).b (point i x) E := by
  have h := onLevel blankTable words (i := i) (Coding.Data.legal_shape m)
  obtain ⟨e,f,g,_,ab,bc⟩ := aligned blankTable words i
  exact ⟨fun j => h.ladder (good j),fun j => h.row (good j) 0 e (ab.trans bc).le,
    fun j => h.row (good j) 1 f bc.le,fun j => h.row (good j) 2 g le_rfl⟩

end Layout

namespace Page
open Layout
variable (A : P.Page i)

abbrev J (A : P.Page i) := {j : Index κ // Ladder (A.b.catalog j)}

def stage := (grid i).stage Ground.empty (fun _ : A.J => ladder_exists.choose)
  (fun _ => ladder_exists.choose_spec)

def chart : Chart P.F i A.stage where
  node := (grid i).body
  injective := fun _ _ nx ny => (grid i).body_inj nx ny
  legal := fun _ nx => (grid i).known nx
  allNodes := fun _ hx => (grid i).body_onto hx.1
  below := fun _ _ nx ny => (grid i).below nx ny
  height := fun _ nx => ((grid i).ht_eq nx).symm
  item := (grid i).level.elem
  level := (grid i).level.mem
  allItems := (grid i).level.onto
  contains := fun _ _ _ => Iff.rfl
  label := ⟨fun j => .inl j.val,fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  named := by
    intro j
    change (P.M (Order.succ i)).named (.inl j.val)
    rw [A.eq]
    exact j.property
  allLabels := by
    rintro (j|z) h
    · change (P.M (Order.succ i)).named (.inl j) at h
      rw [A.eq] at h
      exact ⟨⟨j,h⟩,rfl⟩
    change (P.M (Order.succ i)).named (.inr z) at h
    rw [A.eq] at h
    exact False.elim h

end Page
end Program
end
end PaperII.HighSecond
