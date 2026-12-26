import Moore.Block

/-!
Finite ground names for one block. Nodes carry their side bit. A name
tests the scheduled word only at the coordinates in its two finite graphs.
The order uses stored edges on the fixed paths and never evaluates the word.
-/
namespace Moore.Mixed.Block
open Set Branches
open Continuum (Cohen)
open scoped Classical
noncomputable section

abbrev Tag (Idx : Type) := (Idx × ℕ) × Bool × Level
abbrev Entry (Idx : Type) := Tag Idx × ℕ
@[ext] structure Raw (Idx V : Type) where
  branch : Finset (Tag Idx)
  color : Finset (Entry Idx)
  bits : Cohen V Bool

variable {T : Template} {Idx V : Type} (path : Idx → Branch T.tree)

def Present (a : Tag Idx) :=
  a.2.2 ∈ T.along (path a.1.1) a.1.2 a.2.1

def Before (a b : Tag Idx) :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
    (a.2.2 = b.2.2 ∨ ∃ i, T.edge ((path a.1.1).node i).val a.1.2 a.2.1 a.2.2 b.2.2)

def Conflict (a b : Entry Idx) :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
  (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ (Before path a.1 b.1 ∨ Before path b.1 a.1))

/-- The common value order is an ordinary partial order with top.
The first coordinate records the complete set of predecessors. -/
abbrev Values (Idx V : Type) :=
  (Set (Tag Idx))ᵒᵈ × (Set (Entry Idx))ᵒᵈ × Cohen V Bool

def value (r : Raw Idx V) : Values Idx V :=
  (OrderDual.toDual {a | Present path a ∧ ∃ b ∈ r.branch, Before path a b},
    OrderDual.toDual (r.color : Set (Entry Idx)),r.bits)

def blank : Raw Idx V := ⟨∅,∅,⊤⟩

theorem blank_value : value path (blank : Raw Idx V) = ⊤ := by
  apply Prod.ext
  · apply (OrderDual.ofDual : (Set (Tag Idx))ᵒᵈ ≃ _).injective
    change {a | Present path a ∧ ∃ b ∈ (∅ : Finset (Tag Idx)), Before path a b} = ∅
    simp
  · refine Prod.ext ?_ rfl
    apply (OrderDual.ofDual : (Set (Entry Idx))ᵒᵈ ≃ _).injective
    change ((∅ : Finset (Entry Idx)) : Set (Entry Idx)) = ∅
    simp

variable (D : Plan T Idx)

abbrev bit (k : Idx × ℕ) := D.schedule k.1 k.2
abbrev Plus (k : Idx × ℕ) := ↥(T.along (D.path k.1) k.2 (bit D k))
abbrev Minus (k : Idx × ℕ) := ↥(T.along (D.path k.1) k.2 (!(bit D k)))

structure Valid (r : Raw Idx V) : Prop where
  branch : ∀ a ∈ r.branch, Present D.path a ∧ a.2.1 = bit D a.1
  unique : ∀ a ∈ r.branch, ∀ b ∈ r.branch, a.1 = b.1 → a = b
  color : ∀ a ∈ r.color, Present D.path a.1 ∧ a.1.2.1 = !(bit D a.1.1)
  safe : ∀ a ∈ r.color, ∀ b ∈ r.color, ¬ Conflict D.path a b

theorem valid_blank : Valid D (blank : Raw Idx V) := by
  constructor <;> simp [blank]

def sites (r : Raw Idx V) : Finset (Idx × ℕ) :=
  r.branch.image Prod.fst ∪ r.color.image (fun a => a.1.1)

def changeWords (s : Idx → Word) : Plan T Idx := {D with schedule := s}

theorem valid_local (r : Raw Idx V) (s : Idx → Word)
    (same : ∀ k ∈ sites r, bit D k = s k.1 k.2) :
    Valid D r ↔ Valid (changeWords D s) r := by
  have pos (a) (ha : a ∈ r.branch) :
      bit D a.1 = bit (changeWords D s) a.1 :=
    same _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst ha))
  have neg (a) (ha : a ∈ r.color) :
      bit D a.1.1 = bit (changeWords D s) a.1.1 :=
    same _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => a.1.1) ha))
  constructor
  · intro h
    exact ⟨fun a m => (pos a m) ▸ h.branch a m,h.unique,
      fun a m => by rw [← neg a m]; exact h.color a m,h.safe⟩
  · intro h
    exact ⟨fun a m => by rw [pos a m]; exact h.branch a m,h.unique,
      fun a m => by rw [neg a m]; exact h.color a m,h.safe⟩

def node (k) (x : Plus D k) : Tag Idx := (k,bit D k,x.val)
def back (x : Σ k, Minus D k) : Tag Idx := (x.1,!(bit D x.1),x.2.val)
def paint (x : (Σ k, Minus D k) × ℕ) : Entry Idx := (back D x.1,x.2)

theorem back_inj : Function.Injective (back D) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have e : k = l := congrArg Prod.fst h
  subst l
  exact congrArg (Sigma.mk k) (Subtype.ext (congrArg (fun a => a.2.2) h))

theorem paint_inj : Function.Injective (paint D) :=
  fun _ _ h => Prod.ext (back_inj D (congrArg Prod.fst h)) (Prod.mk.inj h).2

theorem before_node {k} (x y : Plus D k) :
    Before D.path (node D k x) (node D k y) ↔ (pos D k).rel x y := by
  unfold pos
  rw [(D.sides _ _ _).runs]
  simp [Before,node,Subtype.ext_iff,bit]

theorem before_back (x y : Σ k, Minus D k) :
    Before D.path (back D x) (back D y) ↔ (Forest.sum (neg D)).rel x y := by
  rcases x with ⟨k,x⟩
  rcases y with ⟨l,y⟩
  by_cases h : k = l
  · subst l
    change _ ↔ Forest.rel (neg D) ⟨k,x⟩ ⟨k,y⟩
    rw [Forest.at_tag]
    unfold neg
    rw [(D.sides _ _ _).runs]
    simp [Before,back,Subtype.ext_iff,bit]
  · exact iff_of_false (fun a => h a.1) (fun a => h (Exists.choose a))

theorem conflict_paint (x y : (Σ k, Minus D k) × ℕ) :
    Conflict D.path (paint D x) (paint D y) ↔ Wide.Clash (Forest.sum (neg D)) x y := by
  simp only [Conflict,paint,before_back,ne_eq,(back_inj D).eq_iff,Wide.Clash]

abbrev Full (V : Type) := Conditions D Unit V

def encode (p : Full D V) : Raw Idx V :=
  ⟨p.1.1.2.fin.toFinset.image (fun k => node D k (p.1.1.2.val k)),
    p.1.2.val.image (paint D), p.2⟩

theorem encode_branch {p : Full D V} {a : Tag Idx} :
    a ∈ (encode D p).branch ↔ ∃ k ∈ p.1.1.2.supp, node D k (p.1.1.2.val k) = a := by
  simp [encode]

theorem encode_color {p : Full D V} {a : Entry Idx} :
    a ∈ (encode D p).color ↔ ∃ x ∈ p.1.2.val, paint D x = a := Finset.mem_image

theorem encode_valid (p : Full D V) : Valid D (encode D p) := by
  constructor
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := (encode_branch D).mp ha
    exact ⟨(p.1.1.2.val k).property,rfl⟩
  · intro a ha b hb h
    obtain ⟨k,_,rfl⟩ := (encode_branch D).mp ha
    obtain ⟨l,_,rfl⟩ := (encode_branch D).mp hb
    change k = l at h
    rw [h]
  · intro a ha
    obtain ⟨x,_,rfl⟩ := (encode_color D).mp ha
    exact ⟨x.1.2.property,rfl⟩
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := (encode_color D).mp ha
    obtain ⟨y,hy,rfl⟩ := (encode_color D).mp hb
    exact p.1.2.ok.2 _ hx _ hy ((conflict_paint D _ _).mp h)

/-- A node in each positive side is used only to fill unused slots of
the redundant representation. No default is included in a ground label. -/
def Roots := ∀ k, Nonempty (Plus D k)

theorem encode_surj (roots : Roots D) {r : Raw Idx V} (h : Valid D r) :
    ∃ p : Full D V, encode D p = r := by
  let s := r.branch.image Prod.fst
  have ex (k : Idx × ℕ) : ∃ x : Plus D k, k ∈ s → node D k x ∈ r.branch := by
    by_cases kh : k ∈ s
    · obtain ⟨⟨l,d,v⟩,m,e⟩ := Finset.mem_image.mp kh
      change l = k at e
      subst l
      obtain ⟨hv,b⟩ := h.branch _ m
      change d = bit D k at b
      subst d
      exact ⟨⟨v,hv⟩,fun _ => m⟩
    · exact ⟨Classical.choice (roots k),fun l => (kh l).elim⟩
  choose f hf using ex
  let p : Positive (pos D) := ⟨s,s.finite_toSet,f⟩
  have hit (a : ↥r.color) : ∃ x, paint D x = a.val := by
    obtain ⟨⟨⟨k,d,v⟩,n⟩,m⟩ := a
    obtain ⟨hv,b⟩ := h.color _ m
    change d = !(bit D k) at b
    subst d
    exact ⟨(⟨k,⟨v,hv⟩⟩,n),rfl⟩
  choose g hg using hit
  let t := r.color.attach.image g
  have im {x} (hx : x ∈ t) : paint D x ∈ r.color := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    rw [hg]
    exact a.property
  let q : Color (Forest.sum (neg D)) := ⟨t,fun _ _ => mem_univ _,fun x hx y hy cl =>
    h.safe _ (im hx) _ (im hy) ((conflict_paint D x y).mpr cl)⟩
  refine ⟨((((),p),q),r.bits),Raw.ext ?_ ?_ rfl⟩
  · ext a
    rw [encode_branch]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact hf k hk
    · intro ha
      have m : a.1 ∈ s := Finset.mem_image_of_mem _ ha
      exact ⟨a.1,m,h.unique _ (hf _ m) _ ha rfl⟩
  · ext a
    rw [encode_color]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact im hx
    · intro ha
      exact ⟨g ⟨a,ha⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hg _⟩

def predecessors (p : Full D V) : Set (Tag Idx) :=
  OrderDual.ofDual (value D.path (encode D p)).1

theorem mem_pred {p : Full D V} {a : Tag Idx} :
    a ∈ predecessors D p ↔ ∃ k ∈ p.1.1.2.supp, ∃ v : Plus D k,
      node D k v = a ∧ (pos D k).rel v (p.1.1.2.val k) := by
  constructor
  · rintro ⟨pr,b,hb,lt⟩
    obtain ⟨k,m,rfl⟩ := (encode_branch D).mp hb
    obtain ⟨l,d,x⟩ := a
    have e : l = k := lt.1
    subst l
    have e : d = bit D k := lt.2.1
    subst d
    exact ⟨k,m,⟨x,pr⟩,rfl,(before_node D _ _).mp lt⟩
  · rintro ⟨k,m,v,rfl,lt⟩
    exact ⟨v.property,_,(encode_branch D).mpr ⟨k,m,rfl⟩,(before_node D _ _).mpr lt⟩

theorem encode_order {p q : Full D V} :
    value D.path (encode D p) ≤ value D.path (encode D q) ↔ p ≤ q := by
  constructor
  · intro h
    have sub : predecessors D q ⊆ predecessors D p := h.1
    have ext (k) (m : k ∈ q.1.1.2.supp) :
        k ∈ p.1.1.2.supp ∧ (pos D k).rel (q.1.1.2.val k) (p.1.1.2.val k) := by
      obtain ⟨l,n,w,e,u⟩ := (mem_pred D).mp
        (sub ((mem_pred D).mpr ⟨k,m,q.1.1.2.val k,rfl,(pos D k).refl _⟩))
      have eq : l = k := congrArg Prod.fst e
      subst l
      have same : w = q.1.1.2.val k := Subtype.ext (congrArg (fun a => a.2.2) e)
      exact ⟨n,same ▸ u⟩
    refine ⟨⟨⟨by trivial,(fun _ m => (ext _ m).1),fun k m => (ext k m).2⟩,?_⟩,h.2.2⟩
    intro x hx
    have col : (encode D q).color ⊆ (encode D p).color := h.2.1
    obtain ⟨y,m,e⟩ := (encode_color D).mp (col ((encode_color D).mpr ⟨x,hx,rfl⟩))
    exact (paint_inj D e) ▸ m
  · intro h
    refine ⟨?_,?_,h.2⟩
    · change predecessors D q ⊆ predecessors D p
      intro a ha
      obtain ⟨k,m,v,e,lt⟩ := (mem_pred D).mp ha
      exact (mem_pred D).mpr ⟨k,h.1.1.2.1 m,v,e,(pos D k).trans lt (h.1.1.2.2 k m)⟩
    · change (encode D q).color ⊆ (encode D p).color
      intro a ha
      obtain ⟨x,m,e⟩ := (encode_color D).mp ha
      exact (encode_color D).mpr ⟨x,h.1.2 m,e⟩

end
end Moore.Mixed.Block
