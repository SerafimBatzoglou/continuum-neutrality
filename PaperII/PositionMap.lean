import Neutral.Segment

/-! # Small partial maps with a Boolean domain -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName
open scoped Classical
abbrev K := Cardinal.{0}
abbrev O := Ordinal.{0}
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

/-- The occupied domain of the partial map is the range of a partial
map indexed by κ. The witness is a Boolean relation at the same prefix. -/
structure Map (P : Type) [Preorder P] (κ : K) (Y X : Type) where
  bit : Y → X → Value P
  single : ∀ p y x z, (bit y x).atCond p → (bit y z).atCond p → x = z
  address : Y → Index κ → Value P
  reach : ∀ y x p, (bit y x).atCond p → (⨆ k, address y k).atCond p
  apart : ∀ k y z p, (address y k).atCond p → (address z k).atCond p → y = z

namespace Map
variable {G H : Map P κ Y X}

instance : Inhabited (Map P κ Y X) where
  default := ⟨fun _ _ => ⊥,fun _ _ _ _ h => False.elim h,fun _ _ => ⊥,
    fun _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩

/-- Refinement tested below the current prefix. -/
def Refines (p : P) (G H : Map P κ Y X) :=
  ∀ q ≤ p, ∀ y x, (H.bit y x).atCond q → (G.bit y x).atCond q

abbrev order (p : P) : Preorder (Map P κ Y X) where
  le := Refines p
  le_refl _ _ _ _ _ u := u
  le_trans _ _ _ h g q l y x v := h q l y x (g q l y x v)

theorem Refines.down (h : Refines p G H) (l : q ≤ p) : Refines q G H :=
  fun _ d => h _ (d.trans l)

/-- Combine a family of partial maps. Different labels using the same
address block must have disjoint Boolean supports. -/
theorem merge (hi : ℵ₀ ≤ κ) (size : #S ≤ κ) (A : J → Map P κ Y X)
    (w : J → Value P) (block : J → S)
    (split : ∀ j k p, (w j).atCond p → (w k).atCond p → block j = block k → j = k)
    (coh : ∀ j k p, (w j).atCond p → (w k).atCond p → ∀ y x z,
      ((A j).bit y x).atCond p → ((A k).bit y z).atCond p → x = z) :
    ∃ B : Map P κ Y X, ∀ j p, (w j).atCond p → Refines p B (A j) := by
  obtain ⟨e⟩ : Nonempty ((S × Index κ) ↪ Index κ) := (le_def _ _).mp
    ((Iteration.ListName.prod hi size (mk_ord_toType _).le).trans_eq (mk_ord_toType _).symm)
  let bit (y : Y) (x : X) := ⨆ j, w j ⊓ (A j).bit y x
  let address (y : Y) (k : Index κ) :=
    ⨆ a : {a : J × Index κ // e (block a.1,a.2) = k}, w a.val.1 ⊓ (A a.val.1).address y a.val.2
  have unique (p : P) (y : Y) (x z : X) (h : (bit y x).atCond p)
      (g : (bit y z).atCond p) : x = z := by
    obtain ⟨q,l,i,m,a⟩ := (some_at ..).mp h p le_rfl
    obtain ⟨r,d,j,n,b⟩ := (some_at ..).mp g q l
    exact coh i j r (Value.down _ d m) n y x z (Value.down _ d a) b
  have reach (y : Y) (x : X) (p : P) (h : (bit y x).atCond p) :
      (⨆ k, address y k).atCond p := by
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,d,j,n,b⟩ := (some_at ..).mp h q l
    obtain ⟨s,g,k,c⟩ := (some_at ..).mp ((A j).reach _ _ r b) r le_rfl
    exact ⟨s,g.trans d,e (block j,k), BooleanTest.Game.pick_at
      (⟨(j,k),rfl⟩ : {a : J × Index κ // e (block a.1,a.2) = e (block j,k)})
      ⟨Value.down _ g n,c⟩⟩
  have apart (k : Index κ) (y z : Y) (p : P) (h : (address y k).atCond p)
      (g : (address z k).atCond p) : y = z := by
    obtain ⟨q,l,⟨⟨i,s⟩,es⟩,m,a⟩ := (some_at ..).mp h p le_rfl
    obtain ⟨r,d,⟨⟨j,t⟩,et⟩,n,b⟩ := (some_at ..).mp g q l
    have eq : (block i,s) = (block j,t) := e.injective (es.trans et.symm)
    have ij := split i j r (Value.down _ d m) n (congrArg Prod.fst eq)
    have st : s = t := congrArg Prod.snd eq
    subst j t
    exact (A i).apart _ _ _ _ (Value.down _ d a) b
  refine ⟨⟨bit,unique,address,reach,apart⟩,?_⟩
  exact fun i p h q l y x b => BooleanTest.Game.pick_at i ⟨Value.down _ l h,b⟩

/-- Local bounds for names for decreasing sequences. -/
theorem lower (hi : ℵ₀ ≤ κ) [LinearOrder J] (sz : #J ≤ κ)
    (A : J → Map P κ Y X) (v : Value P)
    (decr : ∀ i j, i ≤ j → ∀ q, v.atCond q → Refines q (A j) (A i)) :
    ∃ B : Map P κ Y X, ∀ i p, v.atCond p → Refines p B (A i) := by
  apply merge hi sz A (fun _ => v) id (fun _ _ _ _ _ h => h)
  intro i j p h _ y x z b c
  rcases le_total i j with e|e
  · exact (A j).single p y x z (decr i j e _ h p le_rfl _ _ b) c
  · exact (A i).single p y x z b (decr j i e _ h p le_rfl _ _ c)

theorem singleton (hi : ℵ₀ ≤ κ) (x : X) (y : Y) :
    ∃ G : Map P κ Y X, ∀ z u p, (G.bit z u).atCond p ↔ z = y ∧ u = x := by
  obtain ⟨k⟩ := Index.nonempty hi
  refine ⟨⟨fun z u => Value.const P (z = y ∧ u = x),?_,
    fun z _ => Value.const P (z = y),?_,?_⟩,fun _ _ _ => Iff.rfl⟩
  · exact fun _ _ _ _ a b => a.2.trans b.2.symm
  · exact fun _ _ _ a => BooleanTest.Game.pick_at k a.1
  · exact fun _ _ _ _ a b => Eq.trans a (Eq.symm b)

theorem add (hi : ℵ₀ ≤ κ) (G : Map P κ Y X) (y : Y) (x : X)
    (fresh : ∀ q ≤ p, ∀ u, ¬ (G.bit y u).atCond q) :
    ∃ H, Refines p H G ∧ (H.bit y x).atCond p := by
  obtain ⟨A,h⟩ := singleton (P := P) hi x y
  let B := fun b : Bool => if b then A else G
  have sz : #Bool ≤ κ := (mk_fintype _).le.trans (natCast_lt_aleph0.le.trans hi)
  obtain ⟨H,w⟩ := merge hi sz B (fun _ => cone p) id (fun _ _ _ _ _ e => e)
    (by
      intro i j r c _ z u v a b
      obtain ⟨s,l,d⟩ := c r le_rfl
      cases i <;> cases j
      · exact G.single _ _ _ _ a b
      · obtain ⟨rfl,_⟩ := (h z v r).mp b
        exact (fresh s d u (Value.down _ l a)).elim
      · obtain ⟨rfl,_⟩ := (h z u r).mp a
        exact (fresh s d v (Value.down _ l b)).elim
      · exact A.single _ _ _ _ a b)
  exact ⟨H,w false p (le_cone.mp le_rfl),w true p (le_cone.mp le_rfl) _ le_rfl _ _
    ((h ..).mpr ⟨rfl,rfl⟩)⟩

end Map

/-- A partial map on I that covers Y on the cone at p. -/
structure Cover (p : P) (I Y : Type) where
  bit : I → Y → Value P
  single : ∀ q ≤ p, ∀ i y z, (bit i y).atCond q → (bit i z).atCond q → y = z
  hits : ∀ y, (⨆ i, bit i y).atCond p

def Covers (p : P) (I Y : Type) := Nonempty (Cover p I Y)

theorem Map.fresh (G : Map P κ Y X) {A : Type} (e : A ↪ Y)
    (h : ¬ Covers p (Index κ) A) :
    ∃ q ≤ p, ∃ a, ∀ r ≤ q, ∀ u, ¬ (G.bit (e a) u).atCond r := by
  by_contra! bad
  apply h
  refine ⟨⟨fun k a => G.address (e a) k,?_,?_⟩⟩
  · exact fun _ _ _ _ _ a b => e.injective (G.apart _ _ _ _ a b)
  intro a
  apply Value.regular
  intro q l
  obtain ⟨r,d,u,m⟩ := bad q l a
  exact ⟨r,d,G.reach _ _ _ m⟩

end PaperII.Position
end
