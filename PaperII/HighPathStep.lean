import PaperII.HighPathAlarm
import PaperII.HighPathListed

/-!
# The complete small-cube procedure
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {D : Type} {θ ρ κ : K}

theorem sheet_small (r : Weak.Room ρ) : #Sheet < ρ := by
  have m := r.prod (nodes_small.trans_lt r.high)
    (mk_le_aleph0.trans_lt r.lower : #(ℕ × ℕ) < ρ)
  apply lt_of_le_of_lt _ (r.sets m)
  exact mk_le_of_injective (f := fun F : Sheet => (F : Set Chip)) (fun _ _ h => Finset.coe_injective h)

def Performs (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ)
    (T : Input (Cond P Y)) (B : Procedure P ρ D) :=
  let _ := B.action.order
  backed (of_proper (B.fits r o).proper)
    ((Bridge.plain B.action.projection Y).table (of_proper o.proper) T)

theorem stage (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (s : SplitReady P κ) (v : TreeLaw T) (c : #Y ≤ ℵ₁) :
    ∃ B : Procedure P ρ D, Performs r o T B := by
  obtain ⟨C,h,W,l⟩ := collapse r o d s v c
  let _ := C.action.order
  have k := C.fits r o
  have a := of_proper o.proper
  have t := of_proper k.proper
  let V := (Bridge.plain C.action.projection Y).table a T
  let H := action t V W
  let _ := H.order
  have g : H.Good := Forest.good (cc t h l)
  have u := of_proper (g.proper k.proper)
  let B := C.append r H (Named.size r k.small (sheet_small r)) g
  let _ := B.action.order
  have z := of_proper (B.fits r o).proper
  let π : Projection (P × B.alphabet) ((P × C.alphabet) × Mix.Name (P × C.alphabet) Sheet) :=
    ⟨fun x => ((x.1,x.2.1),x.2.2),fun _ _ l => l,fun _ y l => ⟨(y.1.1,y.1.2,y.2),l,le_rfl⟩⟩
  let σ : Projection (P × B.alphabet) (P × C.alphabet) :=
    ⟨fun x => (x.1,x.2.1),fun _ _ l => H.base (π.mono l),by
      intro p q l
      obtain ⟨x,b,m⟩ := π.lift p _ (H.same l (π.proj p).2)
      exact ⟨x,b,H.base m⟩⟩
  refine ⟨B,?_⟩
  change backed z ((Bridge.plain B.action.projection Y).table a T)
  rw [Bridge.plain_comp a t z C.action.projection σ B.action.projection (fun _ => rfl),
    Bridge.plain_comp t u z H.projection π σ (fun _ => rfl)]
  exact (Bridge.plain π Y).transfers u z (after t V W l.entries u)

theorem step [Nonempty P] (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (T : Input (Cond P Y)) (c : #Y ≤ ℵ₁) :
    ∃ B : Procedure P ρ D, TreeLaw T → Performs r o T B := by
  by_cases v : TreeLaw T
  · let A := add P (large P)
    let _ := A.order
    have k := add_fits r o
    have a := of_proper o.proper
    have u := of_proper k.proper
    have f := ((Bridge.plain A.projection Y).tree a u
      (fun p => ⟨(p,A.top),rfl⟩) T).mpr v
    obtain ⟨H,n⟩ := stage r k d add_ready f c
    let _ := H.action.order
    have t := of_proper (H.fits r k).proper
    let B := Procedure.prepend r A (Named.size r o.small (cohen_size r (large_lt r o.small)))
      (cohen _ _ _) H
    let _ := B.action.order
    have z := of_proper (B.fits r o).proper
    let π : Projection (P × B.alphabet) ((P × _) × H.alphabet) :=
      ⟨fun x => ((x.1,x.2.1),x.2.2),fun _ _ l => l,
        fun _ y l => ⟨(y.1.1,y.1.2,y.2),l,le_rfl⟩⟩
    let σ : Projection (P × B.alphabet) (P × _) :=
      ⟨fun x => (x.1,x.2.1),fun _ _ l => H.action.base (π.mono l),by
        intro p q l
        obtain ⟨x,b,m⟩ := π.lift p _ (H.action.same l (π.proj p).2)
        exact ⟨x,b,H.action.base m⟩⟩
    refine ⟨B,fun _ => ?_⟩
    change backed z ((Bridge.plain B.action.projection Y).table a T)
    rw [Bridge.plain_comp a u z A.projection σ B.action.projection (fun _ => rfl),
      Bridge.plain_comp u t z H.action.projection π σ (fun _ => rfl)]
    exact (Bridge.plain π Y).transfers t z n
  exact ⟨Procedure.collapse r o d (mk_le_aleph0.trans_lt r.lower : #Empty < ρ),
    fun h => (v h).elim⟩

end Rain

end
end PaperII.HighPath
