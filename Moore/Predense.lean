import Moore.Amalgamation
import Continuum.NiceNames

/-!
Predensity in the product. The selector below can be fixed before choosing
either countable model. Its value is a countable family, indexed by the
internal test-free condition, the last old node and a finite pattern.
-/
namespace Moore.Successor

open Set Continuum
open scoped Classical
noncomputable section

variable {X A C S : Type} [PartialOrder X] [OrderBot X] [Preorder S]
variable (E : Frame X A C) (D : Data X A C → S → Prop)

def Matches (r : Data X A C) (l : X) (F : Finset X) (v : Data X A C) (t : S) : Prop :=
  Valid E v ∧ Ext v r ∧ pattern v l = F ∧ D v t

structure Selector where
  pick : Data X A C → X → Finset X → Set (Data X A C × S)
  count : ∀ r l F, (pick r l F).Countable
  good : ∀ r l F v t, (v,t) ∈ pick r l F → Matches E D r l F v t
  cover : ∀ r l F v t, Matches E D r l F v t →
    ∃ w u, (w,u) ∈ pick r l F ∧ Compatible t u

theorem selector_exists (cc : CCC S) : Nonempty (Selector E D) := by
  have step (r : Data X A C) (l : X) (F : Finset X) :
      ∃ L : Set (Data X A C × S), L.Countable ∧
        (∀ v t, (v,t) ∈ L → Matches E D r l F v t) ∧
        ∀ v t, Matches E D r l F v t → ∃ w u, (w,u) ∈ L ∧ Compatible t u := by
    let U := {t | ∃ v, Matches E D r l F v t}
    obtain ⟨T,hT,ha,hmax⟩ := antichain U
    choose w hw using fun t : T => (show ∃ v, Matches E D r l F v t.val from hT t.property)
    let f (t : T) := (w t,t.val)
    let _ := (cc T ha).to_subtype
    refine ⟨range f,countable_range _,?_,?_⟩
    · rintro v t ⟨i,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact hw i
    · intro v t mt
      obtain ⟨u,hu,hcom⟩ := hmax t ⟨v,mt⟩
      exact ⟨w ⟨u,hu⟩,u,mem_range_self (f := f) ⟨u,hu⟩,hcom⟩
  choose p c a b using step
  exact ⟨⟨p,c,a,b⟩⟩

def DensePairs : Prop :=
  ∀ r, Valid E r → ∀ s, ∃ w t, Valid E w ∧ Ext w r ∧ t ≤ s ∧ D w t

variable {E D} {q : Data X A C} {m : X}

/-- An arbitrary set of internal representatives in the product.
For an elementary submodel R, each countable selection for arguments
in R is contained in R. At l = bottom the pattern is empty. -/
def ClosedAt (L : Selector E D) (r : Data X A C) (l m : X)
    (zone : X → Prop) (accept : Data X A C → S → Prop) : Prop :=
  ∀ F : Finset X, (∀ x ∈ F, x < l) → ∀ v u, (v,u) ∈ L.pick r l F →
    Inside E m zone v ∧ accept v u

/-- The reflected pair need not strengthen the given ccc entry. -/
theorem predense (h : Master E q m) (L : Selector E D) (d : DensePairs E D)
    {zone : X → Prop} {g : X → Finset A} (guards : Shields E q m zone g)
    {accept : Data X A C → S → Prop}
    (internal : ∀ l ∈ q.nodes, l < m → ClosedAt L (trim q m g false) l m zone accept)
    (s : S) : ∃ v u, D v u ∧ accept v u ∧ Compatible s u ∧
      ∃ b, Valid E b ∧ Ext b q ∧ Ext b v := by
  obtain ⟨l,hl,hlm,last⟩ := preceding h.toValid h.actual
  obtain ⟨w,t,hw,ew,ts,dt⟩ := d _ (trim_valid h guards true) s
  let r := trim q m g false
  let F := pattern w l
  have mt : Matches E D r l F w t := ⟨hw,ew.trans (trim_ext q m g),rfl,dt⟩
  obtain ⟨v,u,hu,z,zt,zu⟩ := L.cover r l F w t mt
  obtain ⟨hv,ev,pat,dv⟩ := L.good r l F v u hu
  obtain ⟨ins,acc⟩ := internal l hl hlm F (fun _ e => (Finset.mem_filter.mp e).2) v u hu
  exact ⟨v,u,dv,acc,⟨z,zt.trans ts,zu⟩,joinAt q v m,
    amalgamate h guards hw ew hv ev ins last pat⟩

end
end Moore.Successor
