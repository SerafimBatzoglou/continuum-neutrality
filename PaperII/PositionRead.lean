import PaperII.PositionFusion

/-! # Simultaneous reduction of short names to a prefix -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

namespace Plan
variable [LinearOrder J] [WellFoundedLT J] (L : Plan θ J)

def Coordinated (i : J) (p : L.Whole) (D : X → L.Whole → Prop) :=
  ∀ s ≤ p, ∀ t ≤ p, L.first i s = L.first i t → ∀ x y, D x s → D y t → x = y

theorem coordinate (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) (D : X → L.Whole → Prop)
    (down : ∀ x r s, s ≤ r → D x r → D x s)
    (single : ∀ r ≤ p, ∀ x y, D x r → D y r → x = y)
    (ready : ∀ r ≤ p, ∃ s ≤ r, ∃ x, D x s) :
    ∃ r, L.Pure i r p ∧ L.Coordinated i r D := by
  let S := {a | ∃ s ≤ p, L.first i s = a ∧ ∃ x, D x s}
  obtain ⟨t,sub,anti,pred⟩ := antichain S
  choose v below first x test using fun a : t => sub a.property
  have clash (a b : t) (h : Compatible (L.first i (v a)) (L.first i (v b))) : a = b := by
    rw [first,first] at h
    exact Subtype.ext (by_contra fun ne => anti a.property b.property ne h)
  obtain ⟨r,rp,meet⟩ := L.patch hi i p v below clash
  refine ⟨r,rp,?_⟩
  intro s sr u ur eq y z sy uz
  obtain ⟨d,ds,w,dw⟩ := ready s (sr.trans rp.le)
  obtain ⟨a,m,e,o,k⟩ := pred (L.first i d) ⟨d,ds.trans (sr.trans rp.le),rfl,w,dw⟩
  have es := o.trans (L.le_first ds i)
  have eu := es.trans_eq eq
  have ev : e ≤ L.first i (v ⟨a,m⟩) := by rwa [first]
  have hit (f : L.Whole) (l : f ≤ r) (f' : e ≤ L.first i f) (b : X) (g : D b f) :
      b = x ⟨a,m⟩ := by
    have ef := L.replace_le i f e f'
    have h := meet ⟨a,m⟩ _ (ef.trans l) ((L.replace_first i f e).le.trans ev)
    exact single _ (h.trans (below _)) _ _ (down _ _ _ ef g) (down _ _ _ h (test _))
  exact (hit s sr es y sy).trans (hit u ur eu z uz).symm

theorem reduce (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole)
    (sz : #I ≤ L.base i) (D : I → X → L.Whole → Prop)
    (down : ∀ a x r s, s ≤ r → D a x r → D a x s)
    (single : ∀ a r, r ≤ p → ∀ x y, D a x r → D a y r → x = y)
    (ready : ∀ a r, r ≤ p → ∃ s ≤ r, ∃ x, D a x s) :
    ∃ r ≤ p, ∀ a, L.Coordinated i r (D a) := by
  let b : L.Fiber i (L.first i p) := ⟨p,rfl⟩
  obtain ⟨r,l,coord⟩ := Preparation.Batch.together
    (Neutral.Adjust.height (hi.trans (L.start i))) (L.fiberClosed hi i _) (Order.lt_succ_iff.mpr sz)
    b (fun a s => L.Coordinated i s.get (D a))
    (by
      intro a s h
      have sp := (show L.Pure i s.get p from h).le
      obtain ⟨u,g,w⟩ := L.coordinate hi i s.get (D a) (down a)
        (fun r e => single _ _ (e.trans sp)) (fun r e => ready _ _ (e.trans sp))
      exact ⟨⟨u,g.fixed.trans s.fixed⟩,g,w⟩)
    (by
      intro a s t h g f fs u us
      have ts := (show L.Pure i t.get s.get from h).le
      exact g f (fs.trans ts) u (us.trans ts))
  exact ⟨r.get,(show L.Pure i r.get p from l).le,coord⟩

theorem readBits (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) (f : Index (L.base i) → Value L.Whole) :
    ∃ r ≤ p, ∃ Z : Set (Index (L.base i) × Prefix L.A i),
      ∀ j s, s ≤ r → ((f j).atCond s ↔ (j,L.first i s) ∈ Z) := by
  let D (j : Index (L.base i)) (b : Bool) (s : L.Whole) :=
    if b then (f j).atCond s else (f j)ᶜ.atCond s
  obtain ⟨r,l,h⟩ := L.reduce hi i p (mk_ord_toType _).le D
    (by
      intro j b u s d a
      cases b
      · exact Value.down (f j)ᶜ d a
      · exact Value.down (f j) d a)
    (by
      intro j s _ b c a g
      cases b <;> cases c
      · rfl
      · exact (a s le_rfl g).elim
      · exact (g s le_rfl a).elim
      · rfl)
    (by
      intro j s _
      obtain ⟨t,d,g|g⟩ := (f j).casesAt s
      · exact ⟨t,d,true,g⟩
      · exact ⟨t,d,false,g⟩)
  refine ⟨r,l,{a | ∃ u ≤ r, L.first i u = a.2 ∧ (f a.1).atCond u},?_⟩
  intro j s d
  refine ⟨fun x => ⟨s,d,rfl,x⟩,?_⟩
  rintro ⟨u,k,e,m⟩
  apply Value.regular
  intro t z
  obtain ⟨v,b,g|g⟩ := (f j).casesAt t
  · exact ⟨v,b,g⟩
  have vu := (L.le_first (b.trans z) i).trans_eq e.symm
  have uv := L.replace_le i u _ vu
  exact Bool.noConfusion (h j _ (uv.trans k) v (b.trans (z.trans d))
    (L.replace_first i u _) true false (Value.down _ uv m) g)

theorem strict (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) :
    ¬ Covers p (Index (L.base i)) (Index (L.goal i)) := by
  rintro ⟨G⟩
  let D (j : Index (L.base i)) (x : Option (Index (L.goal i))) (s : L.Whole) :=
    x.elim (∀ t ≤ s, ∀ y, ¬ (G.bit j y).atCond t) (fun y => (G.bit j y).atCond s)
  obtain ⟨r,l,h⟩ := L.reduce hi i p (mk_ord_toType _).le D
    (by
      intro j x u s d a
      cases x
      · exact fun t e => a t (e.trans d)
      · exact Value.down _ d a)
    (by
      intro j s d x y a b
      cases x <;> cases y
      · rfl
      · exact (a s le_rfl _ b).elim
      · exact (b s le_rfl _ a).elim
      · exact congrArg some (G.single s d j _ _ a b))
    (by
      intro j s _
      by_cases e : ∃ t ≤ s, ∃ y, (G.bit j y).atCond t
      · obtain ⟨t,d,y,b⟩ := e
        exact ⟨t,d,some y,b⟩
      · exact ⟨s,le_rfl,none,fun t d y b => e ⟨t,d,y,b⟩⟩)
  choose u le j e using fun x => (some_at ..).mp (G.hits x) r l
  have inj : Function.Injective (fun x => (j x,L.first i (u x))) := by
    intro x y eq
    have a : j x = j y := congrArg Prod.fst eq
    have b : L.first i (u x) = L.first i (u y) := congrArg Prod.snd eq
    have c : (G.bit (j x) y).atCond (u y) := by rw [a]; exact e y
    exact Option.some.inj (h (j x) _ (le x) _ (le y) b (some x) (some y) (e x) c)
  have sz := Iteration.ListName.prod ((hi.trans (L.start i)).trans
    (le_max_left (L.base i) #(Prefix L.A i))) ((mk_ord_toType _).le.trans (le_max_left ..))
    (le_max_right ..)
  exact (Order.lt_succ _).not_ge ((mk_ord_toType (L.goal i)).ge.trans
    ((mk_le_of_injective inj).trans sz))

end Plan

end PaperII.Position
end
