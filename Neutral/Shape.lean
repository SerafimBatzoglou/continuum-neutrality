import Neutral.Guards
import Neutral.Closure
/-! Countable nodes for the compact-family end-extension forcing. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
open scoped Classical
noncomputable section
variable {a b c k : O} {X Y Z : Set c.ToType}

structure Shape (X : Set c.ToType) : Prop where
  small : X.Countable
  initial : InitialMu X

structure Ahead (a b : O) (X Y : Set c.ToType) : Prop where
  sub : X ⊆ Y
  height : otp X ω₁ < otp Y ω₁
  first : CutBound X Y a
  second : CutBound X Y b
  third : CutBound X Y c

theorem Ahead.widen (p : Ahead a b X Y) (h : Y ⊆ Z) : Ahead a b X Z := by
  have keep {k} (l : CutBound X Y k) : CutBound X Z k := by
    obtain ⟨y,m,e⟩ := l
    exact ⟨y,⟨h m.1,m.2⟩,e⟩
  exact ⟨p.sub.trans h,p.height.trans_le (type_mono
    (fun _ e => ⟨h e.1,e.2⟩ : proj Y ω₁ ⊆ proj Z ω₁)),
    keep p.first,keep p.second,keep p.third⟩

theorem Ahead.shrink (p : Ahead a b Y Z) (h : X ⊆ Y) : Ahead a b X Z := by
  have keep {k} (l : CutBound Y Z k) : CutBound X Z k := by
    obtain ⟨y,m,e⟩ := l
    exact ⟨y,m,fun x g => e x ⟨h g.1,g.2⟩⟩
  have u : proj X ω₁ ⊆ proj Y ω₁ := fun _ e => ⟨h e.1,e.2⟩
  exact ⟨h.trans p.sub,(type_mono u).trans_lt
    p.height,keep p.first,keep p.second,keep p.third⟩

theorem initial_of_down (h : ω₁ ≤ c) (s : X.Countable)
    (d : ∀ i j : I, up h i ∈ X → j < i → up h j ∈ X) : InitialMu X := by
  obtain ⟨v,b⟩ := Reading.bound (s.preimage (up_mono h).injective)
  obtain ⟨i,hi,min⟩ := wellFounded_lt.has_min {i | up h i ∉ X} ⟨v,fun e => lt_irrefl _ (b v e)⟩
  apply (mu_eq h (ν := i) _).1
  ext j
  change up h j ∈ X ↔ j < i
  constructor
  · intro m
    by_contra! l
    obtain rfl|v := eq_or_lt_of_le l
    · exact hi m
    · exact hi (d _ _ m v)
  · exact fun l => by_contra fun k => min j k l

theorem thicken (h : ω₁ ≤ c) (s : X.Countable) : ∃ Y, Shape Y ∧ X ⊆ Y := by
  obtain ⟨v,b⟩ := Reading.bound (s.preimage (up_mono h).injective)
  let Y := X ∪ up h '' Iio v
  have e : up h ⁻¹' Y = Iio v := by
    ext i
    constructor
    · intro m
      rcases (show up h i ∈ Y from m) with k|⟨j,l,u⟩
      · exact b i k
      · rwa [← (up_mono h).injective u]
    · exact fun m => .inr ⟨i,m,rfl⟩
  exact ⟨Y,⟨s.union ((Branches.initial_countable _).image _),(mu_eq h e).1⟩,subset_union_left⟩

theorem endpoint (h : k ≤ c) (big : Cardinal.aleph 1 < Order.cof k.ToType)
    (s : X.Countable) : ∃ x : c.ToType, x.toOrd.val < k ∧ ∀ p ∈ proj X k, p.toOrd.val < x.toOrd.val := by
  obtain ⟨y,b⟩ := count_bound big (s.preimage (up_mono h).injective)
  refine ⟨up h y,(up_val h _).trans_lt y.toOrd.property,?_⟩
  intro p m
  obtain ⟨i,rfl⟩ := up_onto h m.2
  rw [up_val,up_val]
  exact ToType.mk.symm.strictMono (b i m.1)

theorem extend_shape (K : Cuts a b c) (p : Shape X) (s : Z.Countable) :
    ∃ Y, Shape Y ∧ Z ⊆ Y ∧ Ahead a b X Y := by
  obtain ⟨u,hu,uu⟩ := endpoint K.a_le K.sizes.a p.small
  obtain ⟨v,hv,vv⟩ := endpoint K.b_le K.sizes.largeB p.small
  obtain ⟨w,hw,ww⟩ := endpoint (le_refl c) K.sizes.largeC p.small
  let m : I := ToType.mk ⟨otp X ω₁,p.initial.1⟩
  let x := up K.mu.le m
  have e : x.toOrd.val = otp X ω₁ := (up_val K.mu.le m).trans (by simp [m,ToType.toOrd])
  obtain ⟨Y,r,t⟩ := thicken K.mu.le ((((p.small.union s).insert u).insert v).insert w |>.insert x)
  simp only [insert_subset_iff,union_subset_iff] at t
  obtain ⟨tx,tw,tv,tu,sub,z⟩ := t
  exact ⟨Y,r,z,sub,e ▸ (r.initial.2 x (e.trans_lt p.initial.1)).mp tx,⟨u,⟨tu,hu⟩,uu⟩,
    ⟨v,⟨tv,hv⟩,vv⟩,⟨w,⟨tw,hw⟩,ww⟩⟩
end
end Neutral.Compact
