import Moore.RelativeColor

/-!
From independent future coordinates to a fixed finite set of active
positive coordinates and their opposite specializing orders.
-/
namespace Moore.Relative
open Set Branches Mixed Mixed.Block
open Continuum (Compatible Cohen)
open scoped Classical
noncomputable section

variable {Q P I X V Idx : Type} [Preorder Q] [Preorder P] {T : Template}

theorem RCC.cohen (cc : RCC Q P) (cov : Cover Q) :
    RCC Q (P × Cohen V Bool) := by
  intro I L q l p b big
  let A := fun i => (p i).2.fin.toFinset
  obtain ⟨J,f,u,s,r,le,g,_,_,dis⟩ := delta cov A big
  let mark := fun j : J => fun x : r => (p (f j)).2.val x
  obtain ⟨c,v,_,h⟩ := cov.thin mark g
  obtain ⟨i,j,ne,e,d⟩ := cc _ _ (fun i => (p (f i.val)).1) h
  have eq : mark i = mark j := (show mark i = c from i.property).trans
      (show mark j = c from j.property).symm
  have comp : Compatible (p (f i)).2 (p (f j)).2 := by
    apply Cohen.compat
    intro x hx
    have mem : x ∈ r := dis i j (fun d => ne (congrArg (l ∘ f) d)) e
      (Finset.mem_inter.mpr ⟨((p (f i)).2.fin.mem_toFinset).mpr hx.1,
        ((p (f j)).2.fin.mem_toFinset).mpr hx.2⟩)
    exact congrFun eq ⟨x,mem⟩
  obtain ⟨a,ai,aj⟩ := d
  obtain ⟨w,wi,wj⟩ := comp
  exact ⟨f i,f j,ne,weaken e (le i) (le j),(a,w),⟨ai,wi⟩,⟨aj,wj⟩⟩

def Joint (Q P : Type) [Preorder Q] [Preorder P] (D : Plan T Idx) : Prop :=
  ∀ (J : Type) [Finite J] (u : J → Idx × ℕ) (b : J → Bool),
    Function.Injective (fun j => (u j,b j)) →
      RCC Q (P × ((j : J) → Node (D.sides (u j).1 (u j).2 (b j)).tree))

variable (D : Plan T Idx) (r : Finset (Idx × ℕ))

abbrev PositiveRoot := (k : r) → Node (pos D k)
abbrev NegativeRoot := Forest.sum (fun k : r => neg D k)
abbrev Piece (P V : Type) := ((P × PositiveRoot D r) × Color (NegativeRoot D r)) × Cohen V Bool

theorem joint_piece (h : Joint Q P D) (cov : Cover Q)
    (two : ∀ k, Split (neg D k)) : RCC Q (Piece D r P V) := by
  have base : RCC Q (P × PositiveRoot D r) :=
    h r Subtype.val (fun k => bit D k)
      (fun _ _ e => Subtype.ext (congrArg Prod.fst e))
  intro I' L' q' l' p' b' h'
  refine RCC.cohen (RCC.forest base cov ?_ (fun k : r => two k)) cov q' l' p' h'
  intro a I L q l p b big
  let k : Option r → Idx × ℕ
    | none => a.val
    | some i => i
  let d : Option r → Bool
    | none => !(bit D a)
    | some i => bit D i
  have inj : Function.Injective (fun j => (k j,d j)) := by
    rintro (_|i) (_|j) e
    · rfl
    · obtain ⟨e,u⟩ := Prod.mk.inj e
      change a.val = j.val at e
      change (!(bit D a)) = bit D j at u
      simp [e] at u
    · obtain ⟨e,u⟩ := Prod.mk.inj e
      change i.val = a.val at e
      change bit D i = !(bit D a) at u
      simp [e] at u
    exact congrArg some (Subtype.ext (congrArg Prod.fst e))
  let g (i : I) : (j : Option r) → Node (D.sides (k j).1 (k j).2 (d j)).tree
    | none => (p i).2
    | some a => (p i).1.2 a
  obtain ⟨i,j,ne,c,⟨z,zi,zj⟩⟩ := h _ k d inj q l (fun i => ((p i).1.1,g i)) big
  exact ⟨i,j,ne,c,((z.1,fun k => z.2 (some k)),z.2 none),
    ⟨⟨zi.1,fun k => zi.2 (some k)⟩,zi.2 none⟩,⟨⟨zj.1,fun k => zj.2 (some k)⟩,zj.2 none⟩⟩

end
end Moore.Relative
