import Moore.PathProducts

/-!
# Production of the designated family

Only the layer theorem remains external. A single template works
for all binary paths. A subset of any desired size at most 2^ℵ₁
may be designated before the coding iteration.
-/

namespace Moore.PathFamily
open Branches Set Cardinal
open Mixed.Block (Designated Table)
open Continuum (Index)
open scoped Classical
noncomputable section

theorem path_count : #Path = 2 ^ (ℵ₁ : Cardinal.{0}) := by
  rw [Path,mk_arrow,mk_bool,level_card,lift_id,lift_id]

theorem layer_template (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (L : Layers) (indep : L.Independent) :
    ∃ (T : Template) (H : Designated T Path),
      ∀ p n d i, {u | (H.trees p n d).tree.ht u = i}.Countable := by
  let S := System.mk L (labels ch)
  exact ⟨S.template,S.designated indep,S.countable_level⟩

theorem template (external : BinaryLayerTheorem) (diamond : Diamond) :
    ∃ (T : Template) (H : Designated T Path),
      ∀ p n d i, {u | (H.trees p n d).tree.ht u = i}.Countable := by
  obtain ⟨L,h⟩ := external diamond
  exact layer_template diamond.ch L h

def selected {D : Type} {T : Template} (H : Designated T Path) (f : D ↪ Path) :
    Designated T D where
  path := f.trans H.path
  trees := fun i => H.trees (f i)
  roots := fun i => H.roots (f i)
  normal := fun i => H.normal (f i)
  split := fun i => H.split (f i)
  joint := by
    intro J _ e inj
    let g := fun z : D × Mark => (f z.1,z.2)
    have one : Function.Injective g := by
      rintro ⟨x,a⟩ ⟨y,b⟩ eq
      obtain ⟨ei,em⟩ := Prod.mk.inj eq
      exact Prod.ext (f.injective ei) em
    exact H.joint J (g ∘ e) (one.comp inj)

variable {θ κ : Cardinal.{0}}

theorem designated (external : BinaryLayerTheorem) (diamond : Diamond)
    (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) :
    ∃ (T : Template) (H : Designated T (Index κ)),
      ∀ p n d i, {u | (H.trees p n d).tree.ht u = i}.Countable := by
  obtain ⟨T,H,small⟩ := template external diamond
  obtain ⟨f⟩ : Nonempty (Index κ ↪ Path) :=
    (le_def _ _).mp ((mk_ord_toType κ).le.trans (many.trans_eq path_count.symm))
  exact ⟨T,selected H f,fun j => small (f j)⟩

theorem scheduled (external : BinaryLayerTheorem) (diamond : Diamond)
    (many : κ ≤ 2 ^ (ℵ₁ : Cardinal.{0})) (positive : 0 < θ.ord) (inf : ℵ₀ ≤ κ) (le : θ ≤ κ) :
    ∃ (T : Template) (C : Table T (Index κ) (Index θ)),
      C.Scheduled (fun j => j.toOrd.val) θ.ord := by
  obtain ⟨T,H,_⟩ := designated external diamond many
  obtain ⟨C,s,_⟩ := H.allocate positive inf le (mk_ord_toType κ).ge
  exact ⟨T,C,s⟩

end
end Moore.PathFamily
