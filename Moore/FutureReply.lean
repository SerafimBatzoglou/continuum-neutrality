import Moore.FutureStep
import Moore.ByNames

/-!
The local hypothesis can be stated without any master conclusion or
ccc input. Use a prefix filter, names for the antichains and the
countable answer operations, and the local identifications of sorts.
The active finite block is the one with ground labels.
-/
namespace Moore.Iteration.Future
open Traces Set Skolem Ordinal
open Mixed.Block (Bundle Small)
open Successor (Stage Selector selector_exists)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i α length : O} {U : Type} [Preorder U]
  {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O} {G : Geometry F}

/-- Data at a prefix for a single projected dense family. The output
requirement applies to some selector when at least one exists.
Existence itself will follow from the derived chain condition. -/
structure Reply (C : Mixed.Block.Table T Idx S) (time : S → O)
    (ops : Operations F U) (i : O) (w : W) (D : DenseFamily A L U) where
  filter : PrefixFilter F i w
  ground : Set (Set (Plan A L))
  generic : Meets F i w ground
  defined : GroundBelow F i ground D
  old : Records C A L
  names : Named C time F i w ground old
  words : Idx → Word
  V : Type
  X : Type
  Z : Type
  (J : Type)
  [orderX : PartialOrder X]
  [botX : OrderBot X]
  a : O
  b : O
  c : O
  hc : ω₁ < c
  cuts : Game.Cuts a b c
  stage : Stage X Z J a b hc T.key
  view : View F i w stage (Small (C.row (Order.succ i) words) V)
  nil : stage.body ⊥ = ∅
  inj : view.Distinct
  ladders : ∀ m, m ≠ ⊥ → Game.Cuts.Ladders a b (stage.node m) stage.label
  outputs : Nonempty (Selector stage.frame (view.projected D)) →
    ∃ sel : Selector stage.frame (view.projected D), ∀ t : List (Tag A L U),
      view.answers D cuts sel {x | x ∈ t} ⊆ Operations.active ops i w D t

/-- One set of ground operations for all local dense families and
successor cuts through α. A new world may be used for each request. -/
def Replies (C : Mixed.Block.Table T Idx S) (time : S → O)
    (F : Language A L W B) (α : O) (U : Type) [Preorder U] :=
  ∃ ops : Operations F U,
    ∀ i < α, ∀ q, Good F (Order.succ i) q →
      ∀ D, Dense F (Order.succ i) D →
        ∃ w, F.admits (Order.succ i) w q ∧ Nonempty (Reply C time ops i w D)

theorem Replies.transfer (r : Replies C time F α U) (hF : Persistent F)
    (G : Geometry F) : Transfer C time G α U := by
  obtain ⟨ops,localData⟩ := r
  obtain ⟨d⟩ := choose_antichains U
  refine ⟨d,Operations.rules ops,?_⟩
  intro s h cl _ i hi mi ih test q hq mq D nd hd u
  obtain ⟨w,mem,⟨a⟩⟩ := localData i hi q hq D hd
  let _ := a.orderX
  let _ := a.botX
  have cc := test w a.ground a.old a.filter a.generic a.names a.words a.V
  obtain ⟨sel,out⟩ := a.outputs (selector_exists a.stage.frame (a.view.projected D) cc)
  exact a.view.by_names hF a.filter a.generic a.defined hd ih mi
    (fun _ m => m) (fun _ m => m) (prepared (ops := ops) h cl mi nd)
    a.cuts sel out a.nil a.inj a.ladders ⟨hq,mem⟩ mq u

def AllReplies (C : Mixed.Block.Table T Idx S) (time : S → O)
    (F : Language A L W B) (length : O) : Prop :=
  Replies C time F length Unit ∧
    ∀ α ≤ length, ∀ u : Bundle S Idx, u.Unused time α → Replies C time F α (C.product u)

/-- No prefix chain condition or successor master implication in the
hypotheses. Names, closure operations and quotient data remain explicit. -/
theorem AllReplies.result (reply : AllReplies C time F length) (hF : Persistent F)
    (G : Geometry F) (schedule : C.Scheduled time length) :
    Rich F length ∧ ∀ α ≤ length, Keeps C time F α := by
  have lift : Transfers C time G length :=
    fun α hi u hu => (reply.2 α hi u hu).transfer hF G
  exact ⟨rich hF schedule lift (reply.1.transfer hF G),simultaneous hF schedule lift⟩

end
end Moore.Iteration.Future
