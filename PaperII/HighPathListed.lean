import PaperII.HighPathCopy
import PaperII.HighPathPalette

/-!
# Listing on the small cube after the closed collapse
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P}   {κ : K}
  {r s : Cond P Y}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest (Shelf)
variable {T : Input (Cond P Y)}

theorem listed (t : Traces P) (c : Tagging Y) (h : TreeLaw T)
    (r : SplitReady P κ)
    (u : @Traces _ (Drop.block P I X).order)
    (s : @Iteration.Surjects _ (Drop.block P I X).order (Index ℵ₁) (Option (Shelf T))) :
    let A := Drop.block P I X
    let _ := A.order
    let V := (Bridge.plain A.projection Y).table t T
    TreeLaw V ∧ ∃ W, Complete V W := by
  let A := Drop.block P I X
  let _ := A.order
  let g := gate t c
  let _ := g.order I X
  let V := (Bridge.plain A.projection Y).table t T
  let d := dense I X t c
  have link : d.Links (Forest.pull (g.fst I X) T) V := by
    intro f a
    exact (Bridge.plain_iff t u (π := A.projection) (a := (a.1.stem,a.2))
      (r := a.1) rfl (T f)).symm
  obtain ⟨W,e⟩ := g.lists h t r (carry_surj (g.snd I X) s)
  exact ⟨Rectangle.Dense.first link ((Forest.pulled _ _).tree h),
    _,Rectangle.Dense.complete link e⟩

variable {ρ : K} {D : Type}

theorem small (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (c : #Y ≤ ℵ₁) :
    #(Cond P Y) < ρ := by
  have l := Named.size r o.small ((Neutral.Random.cut_size c).trans_lt r.high)
  apply lt_of_le_of_lt _ (r.prod o.small (r.arrow
    (mk_le_aleph0.trans_lt r.lower : #ℕ < ρ) l))
  apply mk_le_of_injective (f := fun a : Cond P Y => (a.stem,a.event))
  rintro ⟨p,a,_,_⟩ ⟨q,b,_,_⟩ e
  change (p,a) = (q,b) at e
  cases e
  rfl

theorem collapse (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (s : SplitReady P κ) (v : TreeLaw T) (c : #Y ≤ ℵ₁) :
    ∃ C : Procedure P ρ D, let _ := C.action.order
      let V := (Bridge.plain C.action.projection Y).table (of_proper o.proper) T
      TreeLaw V ∧ ∃ W, Complete V W := by
  let X := Option (Shelf T)
  let C := Procedure.collapse r o d (r.opt (Forest.shelf_small r (small r o c) T))
  let _ := C.action.order
  have i : Uncountable (Index ℵ₁) :=
    aleph0_lt_mk_iff.mp ((mk_ord_toType ℵ₁).symm ▸ aleph0_lt_aleph_one)
  have surj : Iteration.Surjects (P × C.alphabet) (Index ℵ₁) X := by
    let _ := (Drop.block P (Index ℵ₁) (Option (D ⊕ X))).order
    apply shrink (Drop.surjects (I := Index ℵ₁) (X := Option (D ⊕ X)))
    exact mk_le_of_injective (f := fun x : X => some (Sum.inr x : D ⊕ X))
      (fun _ _ e => Sum.inr.inj (Option.some.inj e))
  let _ := (Drop.block P (Index ℵ₁) (Option (D ⊕ X))).order
  exact ⟨C,listed (I := Index ℵ₁) (X := Option (D ⊕ X)) (of_proper o.proper)
    (Classical.choice (tags c)) v s (of_proper (C.fits r o).proper) surj⟩

end Rain

end
end PaperII.HighPath
