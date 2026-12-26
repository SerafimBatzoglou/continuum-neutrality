import Moore.ForcedGuards

/-!
# Countably many prefix requirements

All filters used here are constructed in the ground model. The type
of requirements may be large. At each use only countably many of
them are imposed, and the descending sequence is taken below a fixed
condition.
-/
namespace Moore.Game.Forced
open Set
open scoped Classical
noncomputable section

variable {Q : Type} [Preorder Q] {p : Q} {G : Set Q} {P V : Set Q → Prop}

structure ChainAt (p : Q) (G : Set Q) : Prop where
  mem : p ∈ G
  le : ∀ q ∈ G, q ≤ p
  dir : DirectedOn (· ≥ ·) G

def Along (p : Q) (P : Set Q → Prop) : Prop :=
  ∃ D : Set (Set Q), D.Countable ∧ (∀ d ∈ D, ∀ q ≤ p, ∃ r ≤ q, r ∈ d) ∧
    ∀ G, ChainAt p G → (∀ d ∈ D, ∃ q ∈ G, q ∈ d) → P G

namespace Along

theorem all (h : ∀ G, ChainAt p G → P G) : Along p P :=
  ⟨∅,countable_empty,by simp,fun g c _ => h g c⟩

theorem mono (h : Along p P) (f : ∀ G, ChainAt p G → P G → V G) : Along p V := by
  obtain ⟨d,c,m,k⟩ := h
  exact ⟨d,c,m,fun g a b => f g a (k g a b)⟩

theorem and (h : Along p P) (k : Along p V) : Along p (fun g => P g ∧ V g) := by
  obtain ⟨d,c,m,r⟩ := h
  obtain ⟨e,b,n,t⟩ := k
  exact ⟨d ∪ e,c.union b,fun x hx => hx.elim (m x) (n x),fun g a z =>
    ⟨r g a (fun x hx => z x (Or.inl hx)),t g a (fun x hx => z x (Or.inr hx))⟩⟩

theorem one (d : Set Q) (h : ∀ q ≤ p, ∃ r ≤ q, r ∈ d) :
    Along p fun g => ∃ q ∈ g, q ∈ d :=
  ⟨{d},countable_singleton _,by simpa using h,fun _ _ z => z d (mem_singleton _)⟩

theorem count {ι : Type*} [Countable ι] {R : ι → Set Q → Prop} (h : ∀ i, Along p (R i)) :
    Along p fun g => ∀ i, R i g := by
  choose d c m r using h
  refine ⟨⋃ i, d i,countable_iUnion c,?_,fun g a z i =>
    r i g a (fun x hx => z x (mem_iUnion.mpr ⟨i,hx⟩))⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact m i x hi

theorem each {ι : Type*} {s : Set ι} (cnt : s.Countable)
    {R : ι → Set Q → Prop} (h : ∀ i ∈ s, Along p (R i)) :
    Along p fun g => ∀ i ∈ s, R i g := by
  let _ := cnt.to_subtype
  exact (count (R := fun i : s => R i.val) (fun i => h _ i.property)).mono
    fun _ _ k i hi => k ⟨i,hi⟩

theorem respond (b v : Q → Prop) (down : ∀ q r, r ≤ q → b q → b r)
    (dense : ∀ q ≤ p, b q → ∃ r ≤ q, v r) :
    Along p fun g => (∃ q ∈ g, b q) → ∃ r ∈ g, v r := by
  let d := {q | (¬∃ t ≤ q, b t) ∨ v q}
  have h : ∀ q ≤ p, ∃ r ≤ q, r ∈ d := by
    intro q hq
    by_cases e : ∃ t ≤ q, b t
    · obtain ⟨t,tq,bt⟩ := e
      obtain ⟨r,rt,k⟩ := dense t (tq.trans hq) bt
      exact ⟨r,rt.trans tq,Or.inr k⟩
    exact ⟨q,le_rfl,Or.inl e⟩
  apply (one d h).mono
  rintro g a ⟨q,hq,z⟩ ⟨t,ht,bt⟩
  obtain ⟨r,_,rq,rt⟩ := a.dir _ hq _ ht
  exact ⟨q,hq,Or.resolve_left z (fun no => no ⟨r,rq,down t r rt bt⟩)⟩

theorem exists_chain (h : Along p P) : ∃ g, ChainAt p g ∧ P g := by
  obtain ⟨D,c,d,m⟩ := h
  obtain ⟨f,hf⟩ := c.to_subtype.exists_injective_nat
  let X := {q : Q // q ≤ p}
  have step (n : ℕ) (x : X) :
      ∃ y : X, y ≤ x ∧ ∀ i : D, f i = n → y.val ∈ i.val := by
    by_cases e : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨r,l,z⟩ := d i.val i.property _ x.property
      exact ⟨⟨r,l.trans x.property⟩,l,fun j eq => hf eq ▸ z⟩
    exact ⟨x,le_rfl,fun i k => (e ⟨i,k⟩).elim⟩
  choose next' l k using step
  let seq : ℕ → X := Nat.rec ⟨p,le_rfl⟩ next'
  have a : Antitone seq := antitone_nat_of_succ_le (fun n => l n (seq n))
  let g := range (fun n => (seq n).val)
  have chain : ChainAt p g := by
    refine ⟨⟨0,rfl⟩,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact (seq n).property
    · rintro _ ⟨n,rfl⟩ _ ⟨r,rfl⟩
      exact ⟨_,mem_range_self (max n r),a (le_max_left _ _),a (le_max_right _ _)⟩
  exact ⟨g,chain,m g chain (fun x hx =>
    let i : D := ⟨x,hx⟩
    ⟨(seq (f i + 1)).val,⟨f i + 1,rfl⟩,k (f i) (seq (f i)) i rfl⟩)⟩

end Along
end
end Moore.Game.Forced
