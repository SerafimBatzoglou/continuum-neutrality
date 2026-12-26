import Moore.Selection

/-!
# The actual ordinal scales

Identify each smaller ordinal with its initial segment in the common ambient
ordinal c. The scales on a,b,c are the ranks in Y followed by ladder height.
The scale on ω₁ is just ladder height at the given ordinal.
-/
namespace Moore.Game

open Moore.Reading Set Ordinal
abbrev O := Ordinal.{0}
variable {k a b c : O} {Y X : Set c.ToType} {ι : Type}

noncomputable def up (h : k ≤ c) (x : k.ToType) : c.ToType :=
  ToType.mk ⟨x.toOrd.val,x.toOrd.property.trans_le h⟩

theorem up_val (h : k ≤ c) (x : k.ToType) : (up h x).toOrd.val = x.toOrd.val := by
  simp [up,ToType.toOrd]

theorem up_mono (h : k ≤ c) : StrictMono (up h) := by
  intro x y hxy
  exact ToType.mk.strictMono (show x.toOrd.val < y.toOrd.val from
    ToType.mk.symm.strictMono hxy)

theorem up_onto (h : k ≤ c) {y : c.ToType} (hy : y.toOrd.val < k) :
    ∃ x, up h x = y := by
  refine ⟨ToType.mk ⟨_,hy⟩,?_⟩
  apply ToType.mk.symm.injective
  exact Subtype.ext ((up_val h _).trans (by simp [ToType.toOrd]))

theorem up_mem (h : k ≤ c) {x : k.ToType} (hx : x ∈ up h ⁻¹' Y) :
    up h x ∈ proj Y k := ⟨hx,by rw [up_val]; exact x.toOrd.property⟩

theorem up_same (x : c.ToType) : up (le_refl c) x = x := by
  apply ToType.mk.symm.injective
  exact Subtype.ext (up_val _ _)

/-- The rank of a member of a projection is the order type below that member. -/
theorem rank_eq (x : proj Y k) :
    typein LT.lt x = otp Y x.val.toOrd.val := by
  rw [← type_Iio_lt]
  apply type_eq.mpr
  let f : Iio x → proj Y x.val.toOrd.val := fun y =>
    ⟨y.val.val,y.val.property.1,ToType.mk.symm.strictMono y.property⟩
  let g : proj Y x.val.toOrd.val → Iio x := fun y =>
    ⟨⟨y.val,y.property.1,y.property.2.trans x.property.2⟩,
      (ToType.mk.symm.lt_iff_lt).mp y.property.2⟩
  exact ⟨⟨⟨f,g,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩⟩

theorem rank_unbounded {C : LadderTable} (hl : LadderAt C (otp Y k)) (n : ℕ) :
    ∃ x ∈ proj Y k, n < rankHeight C Y k x := by
  obtain ⟨x,hx⟩ := typein_surj (α := ↥(proj Y k)) LT.lt (hl.2.1 (n+1))
  refine ⟨x.val,x.property,(lt_height_iff hl.1.monotone
    (hl.2.2 _ (rank_lt x.property)) n).mpr ?_⟩
  rw [← rank_eq,hx]
  exact hl.1 (Nat.lt_succ_self _)

theorem image_eq (h : k ≤ c) (C : LadderTable) (n : ℕ) :
    post (up h ⁻¹' X) (rankHeight C Y k ∘ up h) n = imageHeights C X Y k n := by
  ext m
  constructor
  · rintro ⟨hn,x,hx,h⟩
    exact ⟨hn,_,up_mem _ hx,h⟩
  · rintro ⟨hn,y,hy,he⟩
    obtain ⟨x,rfl⟩ := up_onto h hy.2
    exact ⟨hn,x,hy.1,he⟩

/-- The game payoff fixes the μ-projection exactly. -/
theorem mu_eq (h : ω₁ ≤ c) {ν : I} (he : up h ⁻¹' X = Iio ν) :
    InitialMu X ∧ otp X ω₁ = ν.toOrd.val := by
  have mem (x : c.ToType) (hx : x.toOrd.val < ω₁) :
      x ∈ X ↔ x.toOrd.val < ν.toOrd.val := by
    obtain ⟨y,rfl⟩ := up_onto h hx
    rw [up_val]
    change y ∈ up h ⁻¹' X ↔ y.toOrd < ν.toOrd
    rw [he]
    exact ToType.mk.symm.lt_iff_lt.symm
  have eq : otp X ω₁ = ν.toOrd.val := by
    refine Eq.trans ?_ (type_toType ν.toOrd.val)
    apply type_eq.mpr
    let f : proj X ω₁ → ν.toOrd.val.ToType := fun x =>
      ToType.mk ⟨_,(mem _ x.property.2).mp x.property.1⟩
    have hm : StrictMono f := fun x y hxy =>
      ToType.mk.strictMono (show x.val.toOrd.val < y.val.toOrd.val from
        ToType.mk.symm.strictMono hxy)
    have onto : Function.Surjective f := by
      intro y
      have hlt : y.toOrd.val < ω₁ := lt_trans y.toOrd.property ν.toOrd.property
      let x : c.ToType := ToType.mk ⟨_,hlt.trans_le h⟩
      have hv : x.toOrd.val = y.toOrd.val := by simp [x,ToType.toOrd]
      have hμ := hv.trans_lt hlt
      refine ⟨⟨x,(mem x hμ).mpr (hv.trans_lt y.toOrd.property),hμ⟩,?_⟩
      apply ToType.mk.symm.injective
      apply Subtype.ext
      simpa [f,ToType.toOrd] using hv
    exact ⟨⟨Equiv.ofBijective f ⟨hm.injective,onto⟩,hm.lt_iff_lt⟩⟩
  refine ⟨?_,eq⟩
  unfold InitialMu
  rw [eq]
  exact ⟨ν.toOrd.property,mem⟩

noncomputable def scale (h : k ≤ c) (D : ι → LadderTable)
    (hl : ∀ t, LadderAt (D t) (otp Y k)) : Scale ι k.ToType (up h ⁻¹' Y) where
  h t := rankHeight (D t) Y k ∘ up h
  mono t _ hx _ hy hxy := rankHeight_mono (hl t) (up_mem _ hx) (up_mem _ hy)
    ((up_mono h).monotone hxy)
  unbounded := by
    intro t n
    obtain ⟨x,hx,hlt⟩ := rank_unbounded (hl t) n
    obtain ⟨y,rfl⟩ := up_onto h hx.2
    exact ⟨y,hx.1,hlt⟩

noncomputable def scaleMu (h : ω₁ ≤ c) (D : ι → LadderTable) (hy : InitialMu Y)
    (hl : ∀ t, LadderAt (D t) (otp Y ω₁)) : Scale ι I (up h ⁻¹' Y) where
  h t i := height (D t (otp Y ω₁)) i.toOrd.val
  mono := by
    have lt (i : I) (hi : i ∈ up h ⁻¹' Y) : i.toOrd.val < otp Y ω₁ := by
      rw [← up_val h]
      exact (hy.2 _ (up_mem h hi).2).mp hi
    intro t i hi j hj hij
    apply le_of_not_gt
    intro hgt
    have h' := (lt_height_iff (hl t).1.monotone ((hl t).2.2 _ (lt i hi)) _).mp hgt
    have hij' : i.toOrd.val ≤ j.toOrd.val := ToType.mk.symm.monotone hij
    exact (lt_irrefl _) ((lt_height_iff (hl t).1.monotone
      ((hl t).2.2 _ (lt j hj)) _).mpr (h'.trans_le hij'))
  unbounded := by
    intro t n
    let i : I := ToType.mk ⟨_,((hl t).2.1 (n+1)).trans hy.1⟩
    have hv : i.toOrd.val = D t (otp Y ω₁) (n+1) := by simp [i,ToType.toOrd]
    have hlt := hv.trans_lt ((hl t).2.1 (n+1))
    refine ⟨i,(hy.2 _ ((up_val h i).trans_lt (hlt.trans hy.1))).mpr
      ((up_val h i).trans_lt hlt),?_⟩
    apply (lt_height_iff (hl t).1.monotone ((hl t).2.2 _ hlt) _).mpr
    exact ((hl t).1 (Nat.lt_succ_self _)).trans_eq hv.symm

end Moore.Game
