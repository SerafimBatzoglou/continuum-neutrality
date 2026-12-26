import PaperII.PositionPlan

/-! # Antichain mixing at prefixes of the iteration -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

theorem Map.patch (hi : ℵ₀ ≤ κ) (G : Map P κ Y X)
    (A : I → Map P κ Y X) (v : I → P)
    (anti : ∀ a b, Compatible (v a) (v b) → a = b)
    (le : ∀ a, Map.Refines (v a) (A a) G) :
    ∃ B : Map P κ Y X, (∀ p, Map.Refines p B G) ∧
      ∀ a, Map.Refines (v a) B (A a) := by
  let w (a : Option I) : Value P := a.elim ⊤ (fun i => cone (v i))
  let D (a : Option I) := a.elim G A
  have sz : #Bool ≤ κ := (mk_fintype _).le.trans (natCast_lt_aleph0.le.trans hi)
  have same (a b : I) (p : P) (x : (cone (v a)).atCond p) (y : (cone (v b)).atCond p) :
      a = b := by
    obtain ⟨q,l,m⟩ := x p le_rfl
    obtain ⟨r,e,k⟩ := y q l
    exact anti a b ⟨r,e.trans m,k⟩
  obtain ⟨B,m⟩ := Map.merge hi sz D w Option.isSome
    (by
      intro a b r x y e
      cases a <;> cases b
      · rfl
      · contradiction
      · contradiction
      · exact congrArg some (same _ _ r x y))
    (by
      intro a b r x y i u z c d
      cases a <;> cases b
      · exact G.single _ _ _ _ c d
      · rename_i b
        obtain ⟨s,l,h⟩ := y r le_rfl
        exact (A b).single _ _ _ _ (le b s h _ _ (Value.down _ l c)) (Value.down _ l d)
      · rename_i a
        obtain ⟨s,l,h⟩ := x r le_rfl
        exact (A a).single _ _ _ _ (Value.down _ l c) (le a s h _ _ (Value.down _ l d))
      · rename_i a b
        obtain rfl := same a b r x y
        exact (A a).single _ _ _ _ c d)
  exact ⟨B,fun p => m none p trivial,fun a => m (some a) _ (le_cone.mp le_rfl)⟩

namespace Plan
variable [LinearOrder J] [WellFoundedLT J] (L : Plan θ J)

/-- A stronger comparison that fixes all coordinates before i. -/
structure Pure (i : J) (r s : L.Whole) : Prop where
  fixed : L.first i r = L.first i s
  ext : ∀ j, i ≤ j → ∀ q, Map.Refines q (L.decode j (r j)) (L.decode j (s j))

theorem Pure.le {L : Plan θ J} {i : J} {r s : L.Whole} (h : L.Pure i r s) : r ≤ s := by
  intro j
  rcases lt_or_ge j i with k|k
  · have e : r j = s j := congrArg (fun a : Prefix L.A i => a j k) h.fixed
    rw [e]
    exact (L.full.atStage _ _).le_refl _
  exact h.ext j k _

theorem patch (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) (v : I → L.Whole)
    (le : ∀ a, v a ≤ p)
    (anti : ∀ a b, Compatible (L.first i (v a)) (L.first i (v b)) → a = b) :
    ∃ r, L.Pure i r p ∧ ∀ a, ∀ s ≤ r, L.first i s ≤ L.first i (v a) → s ≤ v a := by
  have make (j : J) : ∃ t : L.A j,
      (j < i → t = p j) ∧
      (i ≤ j → ∀ q, Map.Refines q (L.decode j t) (L.decode j (p j))) ∧
      (i ≤ j → ∀ a, Map.Refines (L.first j (v a)) (L.decode j t) (L.decode j (v a j))) := by
    rcases lt_or_ge j i with l|l
    · exact ⟨p j,fun _ => rfl,fun a => (l.not_ge a).elim,fun a => (l.not_ge a).elim⟩
    have unique (a b : I) (c : Compatible (L.first j (v a)) (L.first j (v b))) : a = b := by
      apply anti
      rcases l.eq_or_lt with e|e
      · exact e.symm ▸ c
      obtain ⟨s,x,y⟩ := c
      exact ⟨before s e,L.le_before e x,L.le_before e y⟩
    obtain ⟨B,h,k⟩ := Map.patch (hi.trans (L.start j)) (L.decode j (p j))
      (fun a => L.decode j (v a j)) (fun a => L.first j (v a)) unique
      (fun a => L.le_row (le a) j)
    obtain ⟨t,e⟩ := L.encode j (L.prior j) B
    change L.decode j t = B at e
    exact ⟨t,fun d => (d.not_ge l).elim,fun _ => e.symm ▸ h,fun _ => e.symm ▸ k⟩
  choose r same ex lifted using make
  refine ⟨r,⟨?_,ex⟩,?_⟩
  · funext j l
    exact same j l
  intro a s sl ml j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases lt_or_ge j i with l|l
    · exact (L.prefix_le ..).mp ml j l
    have below : L.first j s ≤ L.first j (v a) := (L.prefix_le ..).mpr (fun k d => ih k d)
    exact (L.full.atStage j (L.first j s)).le_trans _ (r j) _ (sl j)
      ((lifted j l a).down below)

end Plan

namespace Plan
variable [LinearOrder J] [WellFoundedLT J] (L : Plan θ J)

structure Fiber (i : J) (a : Prefix L.A i) where
  get : L.Whole
  fixed : L.first i get = a

instance fiberOrder (i : J) (a : Prefix L.A i) : Preorder (L.Fiber i a) where
  le u v := L.Pure i u.get v.get
  le_refl _ := ⟨rfl,fun _ _ _ _ _ _ _ h => h⟩
  le_trans _ _ _ h k := ⟨h.fixed.trans k.fixed,
    fun j l p q d y x v => h.ext j l p q d _ _ (k.ext j l p q d y x v)⟩

/-- All suffixes above a fixed prefix, ordered by pure strengthening,
are closed at the next ground cardinal of the representative set. -/
theorem fiberClosed (hi : ℵ₀ ≤ θ) (i : J) (a : Prefix L.A i) :
    ShortClosed (Order.succ (L.base i)) (L.Fiber i a) := by
  intro α f decr
  have sz := Order.lt_succ_iff.mp (Index.small α)
  have make (j : J) : ∃ t : L.A j,
      (∀ h : j < i, t = a j h) ∧
      (i ≤ j → ∀ k q, Map.Refines q (L.decode j t) (L.decode j ((f k).get j))) := by
    rcases lt_or_ge j i with h|h
    · exact ⟨a j h,fun _ => rfl,fun l => (h.not_ge l).elim⟩
    obtain ⟨B,m⟩ := Map.lower (hi.trans (L.start j)) (sz.trans (L.increasing.monotone h))
      (fun k => L.decode j ((f k).get j)) ⊤
      (fun _ _ l p _ => (show L.Pure i _ _ from decr l).ext j h p)
    obtain ⟨t,e⟩ := L.encode j (L.prior j) B
    change L.decode j t = B at e
    exact ⟨t,fun l => (l.not_ge h).elim,fun _ k q => e.symm ▸ m k q trivial⟩
  choose r fix bound using make
  have eq : L.first i r = a := by funext j l; exact fix j l
  exact ⟨⟨r,eq⟩,fun k => ⟨eq.trans (f k).fixed.symm,fun j l => bound j l k⟩⟩

theorem localClosed (hi : ℵ₀ ≤ θ) : L.full.Local (Order.succ θ) := by
  intro i q α f d
  have sz := (Order.lt_succ_iff.mp (Index.small α)).trans (L.start i)
  obtain ⟨B,m⟩ := Map.lower (hi.trans (L.start i)) sz (fun k => L.decode i (f k))
    (cone q) (by
      intro a b l t h r e y x u
      apply Value.regular
      intro s n
      obtain ⟨w,k,v⟩ := h s (n.trans e)
      exact ⟨w,k,(show Map.Refines q (L.decode i (f b)) (L.decode i (f a)) from d l)
        w v y x (Value.down _ (k.trans n) u)⟩)
  obtain ⟨z,ez⟩ := L.encode i (L.prior i) B
  change L.decode i z = B at ez
  refine ⟨z,fun k => ?_⟩
  change Map.Refines q (L.decode i z) (L.decode i (f k))
  rw [ez]
  exact m k q (le_cone.mp le_rfl)

theorem closed (hi : ℵ₀ ≤ θ) : ShortClosed (Order.succ θ) L.Whole :=
  let _ := L.occupied
  Full.closed (L.localClosed hi)

end Plan

end PaperII.Position
end
