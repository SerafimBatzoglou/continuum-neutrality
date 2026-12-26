import Neutral.Schedule
import Neutral.ManualSelector
import Moore.DiamondOrder

/-! Use the accepted ground frame, legal charts and simultaneous induction
for the order defined by the local schedule. -/
namespace Moore.Iteration.Ground
open Moore.Traces Set Cardinal Ordinal Moore.Reading
open Continuum (Index)
noncomputable section
variable {θ κ : K} {T : Template}

variable (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)

def localInterpretation :
    Interpretation (Coding.Labels κ) (Set (Plan Object (Coding.Labels κ)))
      (table.OrderSpace (Coding.Bits κ)) where
  admits := (data table t).localOrder.admits
  named := (data table t).localOrder.named
  read := (data table t).localOrder.read
  allowed := (data table t).localOrder.allowed
  block := (data table t).localOrder.block
  blankOk := (data table t).localOrder.blankOk
  blankTop := (data table t).localOrder.blankTop

def localGeometry : Skolem.Geometry (data table t).localOrder :=
  (localInterpretation table t).geometry

variable (h : Prepared θ) (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ)

def localBounds : (data table t).LocalBounds where
  reg := h.regular
  high := h.large
  exp := h.powers
  lt := lt
  pow := pow
  heights := (localGeometry table t).heights θ.ord
  cut := a
  mono := increasing_a.monotone
  small := (localInterpretation table t).small h
  above := fun i _ => high_a i

variable (ok : Coding.Targets T.key t)
  (scheduled : table.Scheduled (fun j => j.toOrd.val) θ.ord)

include ok h lt pow scheduled in
theorem local_iteration :
    ∀ α ≤ θ.ord, Relative.Base (localGeometry table t) α ∧
      Future.Keeps table (fun j => j.toOrd.val) (data table t).localOrder α := by
  let m := data table t
  let hB := localBounds table t h lt pow
  refine Relative.simultaneous m.localPersistent scheduled ?_
  intro i hi base
  obtain ⟨R,b,e⟩ := hB.books hi
  refine ⟨R,?_⟩
  let C : Coding.Data.Catalogue R := ⟨b.catalog,congrArg Signals.named e,congrArg Signals.test e⟩
  let V := legalChart table t ok C
  have a₀ := legalSetup table t ok C
  have cc := R.chain ((localBounds table t h lt pow).chain.1 i hi)
  have sm : (a i) ≤ Order.cof (cuts i).a.ToType := by
    change a i ≤ Order.cof (a i).ord.ToType
    rw [cof_toType,(regular_a i).cof_ord]
  have gen : ∀ (U : Type) [Preorder U] [Nonempty U],
      Relative.Local table (localGeometry table t) R U := by
    intro U inst ne static d
    apply V.next_step (localGeometry table t) d a₀ (game i) base cc sm
    intro E
    exact Relative.manualPicks (b := b) (congrArg Signals.accepts e) (fun _ _ => rfl) static V E
  refine ⟨gen Unit,?_⟩
  intro u _
  let _ : Nonempty (table.product u) :=
    ⟨fun j => ⟨Classical.choice (scheduled.roots _ _ _ _)⟩⟩
  exact gen _

include ok h lt pow scheduled in
theorem local_models :
    ∀ α ≤ θ.ord, Rich (data table t).localOrder α :=
  fun α ha => (local_iteration table t h lt pow ok scheduled α ha).1.rich

include ok h lt pow scheduled in
theorem local_result :
    ∃ U : Presentation (data table t).localOrder θ.ord,
      Outcome (Cond _ U) θ κ ∧ Nonempty (Coding.Data.LocalBounds.PlanData (data table t) U) :=
  (localBounds table t h lt pow).construct (local_models table t h lt pow ok scheduled)
end
end Moore.Iteration.Ground
