import Moore.GroundFrame
import Moore.Places
import Moore.OrdinalGame

/-!
# The coding recipe with explicit levels

The recipe now needs the arithmetic of the prepared ground and a table
of paths and choices. Height restrictions, cuts, names, level bounds,
the successor block chain condition and the first Cohen projection
are supplied by the constructions. The successor forcing transfer
for the hulls is stated separately.
-/

namespace Moore.Iteration.Ground

open Moore.Traces Set Cardinal Ordinal Moore.Reading
open Continuum (Index)
open scoped Classical
noncomputable section

theorem high_a (i : O) : ℵ₁ < a i := (mu_lt i).trans (τ_lt_a i)

theorem ord_high (i : O) : ω₁ < (a i).ord := by
  rw [← ord_aleph]
  exact ord_lt_ord.mpr (high_a i)

theorem ord_last (i : O) : ω₁ < (c i).ord :=
  (ord_high i).trans (ord_lt_ord.mpr ((a_lt_b i).trans (b_lt_c i)))

def cuts (i : O) : Coding.Cuts :=
  ⟨(a i).ord,(b i).ord,(c i).ord,ord_last i⟩

theorem game (i : O) : Moore.Game.Cuts (cuts i).a (cuts i).b (cuts i).c := by
  refine ⟨ord_last i,(ord_lt_ord.mpr ((a_lt_b i).trans (b_lt_c i))).le,
    (ord_lt_ord.mpr (b_lt_c i)).le,?_,?_,?_⟩
  · exact (high_a i).trans_eq ((Ordinal.cof_toType _).trans (regular_a i).cof_ord).symm
  · exact ((mk_ord_toType _).trans_lt (a_lt_b i)).trans_eq
      ((Ordinal.cof_toType _).trans (regular_b i).cof_ord).symm
  · exact ((mk_ord_toType _).trans_lt (b_lt_c i)).trans_eq
      ((Ordinal.cof_toType _).trans (regular_c i).cof_ord).symm

variable {θ κ : K} {T : Template}

def data (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word) :
    Coding.Data Object T θ κ where
  table := table
  frame := frame
  shape := Skolem.Node frame cut
  cuts := cuts
  target := t

variable (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)

def interpretation :
    Interpretation (Coding.Labels κ) (Set (Plan Object (Coding.Labels κ)))
      (table.OrderSpace (Coding.Bits κ)) where
  admits := (data table t).order.admits
  named := (data table t).order.named
  read := (data table t).order.read
  allowed := (data table t).order.allowed
  block := (data table t).order.block
  blankOk := (data table t).order.blankOk
  blankTop := (data table t).order.blankTop

def geometry : Skolem.Geometry (data table t).order :=
  (interpretation table t).geometry

theorem aligned (i : O) : (data table t).aligned (geometry table t) i := by
  refine ⟨?_,?_,?_,ord_high i,ord_lt_ord.mpr (a_lt_b i),ord_lt_ord.mpr (b_lt_c i)⟩
  · exact congrArg Cardinal.ord (cut_first i).symm
  · exact congrArg Cardinal.ord (cut_second i).symm
  · exact congrArg Cardinal.ord (cut_last i).symm

variable (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)

def bounds : (data table t).Bounds where
  reg := h.regular
  high := h.large
  exp := h.powers
  lt := lt
  pow := pow
  heights := (geometry table t).heights θ.ord
  cut := a
  mono := increasing_a.monotone
  small := (interpretation table t).small h
  above := fun i _ => high_a i

include h lt pow

/-- Regularity of every stage cut in Boolean graph form, at the
prefix where its oscillation game is used. -/
theorem cuts_regular (i : O) (hi : i < θ.ord) (R : Presentation (data table t).order i) :
    ∀ d, Continuum.StationaryName.RegularIn (cut (Order.succ i) d) (Cond _ R) := by
  have cc := R.chain ((bounds table t h lt pow).chain.1 i hi)
  intro d
  apply reg_of_cc (cut_regular _ _) (cut_large _ _) _ cc
  rw [cut_succ]
  unfold triple
  split
  · exact le_rfl
  split
  · exact (a_lt_b i).le
  exact ((a_lt_b i).trans (b_lt_c i)).le

theorem construct {D : AntichainChoice Unit} {E : Type*} {g : Skolem.Rule E}
    {code : Skolem.Tag Object (Coding.Labels κ) Unit ↪ E}
    (step : Skolem.AmbientStep (geometry table t) D θ.ord g code) :
    ∃ U : Presentation (data table t).order θ.ord,
      Outcome (Cond _ U) θ κ ∧ Nonempty (Coding.Data.Bounds.PlanData (data table t) U) :=
  (bounds table t h lt pow).construct step.rich

end
end Moore.Iteration.Ground

