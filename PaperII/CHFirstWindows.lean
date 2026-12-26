import PaperII.CHFirstBands

/-! # Preserving gaps below the previously inserted points -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {a b c : O}

def coord (a b c : O) (i : Fin 3) : O :=
  if i = 0 then a else if i = 1 then b else c

variable {Z : Type} [Preorder Z] {Y : Set c.ToType} {D : LadderTable}

def Backs (S T : Set c.ToType) (k : O) :=
  ∀ x ∈ proj T k, ∃ y ∈ proj S k, x ≤ y

structure Space (a b : O) (Y : Set c.ToType) (Z : Type) [Preorder Z] where
  F : Z → Set c.ToType
  pin : Z → Fin 3 → Set c.ToType
  keep : ∀ z u, z ≤ u → ∀ i, pin z i ⊆ pin u i
  inF : ∀ z i, pin z i ⊆ proj (F z) (coord a b c i)
  sub : ∀ z, F z ⊆ Y
  bounded : ∀ z i, CutBound (F z) Y (coord a b c i)
  step : ∀ z i x, x ∈ proj Y (coord a b c i) → ∃ u ≥ z, ∃ y ∈ pin u i, x ≤ y ∧
    (∀ j, ∀ v ∈ pin z j, Backs (F z) (F u) v.toOrd.val) ∧
    (∀ j, i ≠ j → Backs (F z) (F u) (coord a b c j)) ∧
    ∀ t ∈ proj (F u) y.toOrd.val, t ∈ F z

def GoodFour (D : LadderTable) (a b : O) (Y : Set c.ToType) :=
  ∀ i, LadderAt D (otp Y (coord a b c i))

namespace Space
variable (H : Space a b Y Z) (g : GoodFour D a b Y)

def ranks (Y : Set c.ToType) (D : LadderTable) (a b : O) (i : Fin 3) :=
  rankHeight D Y (coord a b c i)

def heights (Y : Set c.ToType) (D : LadderTable) (a b : O) (X : Set c.ToType) (i : Fin 3) :=
  imageHeights D X Y (coord a b c i) 0

def blocked (D : LadderTable) (z : Z) (i : Fin 3) (n : ℕ) :=
  ∃ y ∈ H.pin z i, n < ranks Y D a b i y ∧
    ∀ x ∈ proj (H.F z) y.toOrd.val, ranks Y D a b i x < n

include g in
theorem bound (z : Z) (i : Fin 3) :
    ∃ n, ∀ k ∈ heights Y D a b (H.F z) i, k < n := by
  obtain ⟨x,v,w⟩ := H.bounded z i
  refine ⟨ranks Y D a b i x + 1,?_⟩
  rintro _ ⟨_,y,h,rfl⟩
  exact Nat.lt_succ_of_le (rankHeight_mono (g i) ⟨H.sub _ h.1,h.2⟩ v
    (ToType.mk.symm.lt_iff_lt.mp (w y h)).le)

include g in
theorem safe (z : Z) (i : Fin 3) (n : ℕ) (h : H.blocked D z i n) :
    n ∉ heights Y D a b (H.F z) i := by
  obtain ⟨y,hy,v,w⟩ := h
  rintro ⟨_,x,b,rfl⟩
  have u := H.inF _ _ hy
  rcases lt_or_ge x y with l|l
  · exact lt_irrefl _ (w x ⟨b.1,ToType.mk.symm.strictMono l⟩)
  exact v.not_ge (rankHeight_mono (g i) ⟨H.sub _ u.1,u.2⟩ ⟨H.sub _ b.1,b.2⟩ l)

def field (g : GoodFour D a b Y) : Field Z where
  possible z := heights Y D a b (H.F z)
  fixed z i := ranks Y D a b i '' (H.pin z i)
  blocked := H.blocked D
  safe := H.safe g
  bound := H.bound g

theorem available (g : GoodFour D a b Y) : (H.field g).Available := by
  intro z i n
  obtain ⟨x,hx,l⟩ := Game.rank_unbounded (g i) n
  obtain ⟨u,s,y,v,d,r,t,old⟩ := H.step z i x hx
  have yk := H.inF u i v
  have m : n < ranks Y D a b i y :=
    l.trans_le (rankHeight_mono (g i) hx ⟨H.sub _ yk.1,yk.2⟩ d)
  obtain ⟨h,w⟩ := H.bound g u i
  have j := w _ ⟨Nat.zero_le _,y,yk,rfl⟩
  refine ⟨u,s,_,m,h,fun i => image_mono (H.keep _ _ s i),?_,?_,
    mem_image_of_mem _ v,?_,fun _ b => (w _ b).trans (Nat.lt_succ_self _),j.le⟩
  · rintro a k ⟨b,m,p,q⟩
    refine ⟨b,H.keep _ _ s _ m,p,?_⟩
    intro x hx
    obtain ⟨y,hy,k⟩ := r _ _ m x hx
    have e := (H.inF _ _ m).2
    exact (rankHeight_mono (g a) ⟨H.sub _ hx.1,hx.2.trans e⟩
      ⟨H.sub _ hy.1,hy.2.trans e⟩ k).trans_lt (q _ hy)
  · intro j g' k a
    rintro _ ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := t j g' x hx
    exact (rankHeight_mono (g j) ⟨H.sub _ hx.1,hx.2⟩ ⟨H.sub _ hy.1,hy.2⟩ e).trans_lt
      (a _ ⟨Nat.zero_le _,y,hy,rfl⟩)
  intro k e a
  exact ⟨y,v,e,fun _ t => a _ ⟨Nat.zero_le _,_,⟨old _ t,t.2.trans yk.2⟩,rfl⟩⟩

theorem stamp (g : GoodFour D a b Y) (z : Z) (n : ℕ) (w : ℕ → Bool) :
    ∃ u ≥ z, ∀ X ⊆ H.F u, (∀ i, H.pin u i ⊆ X) →
      height (D (otp Y ω₁)) (otp X ω₁) ≤ n → ACode.Pass D a b X Y w := by
  obtain ⟨u,l,p⟩ := Field.realize (H.available g) z n w
  refine ⟨u,l,?_⟩
  intro X s k t j hj
  have b' (i) : (H.field g).fixed u i ⊆ heights Y D a b X i := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨Nat.zero_le _,x,⟨k i h,(H.inF _ _ h).2⟩,rfl⟩
  have x (i) : heights Y D a b X i ⊆ (H.field g).possible u i := by
    rintro _ ⟨_,y,h,rfl⟩
    exact ⟨Nat.zero_le _,y,⟨s h.1,h.2⟩,rfl⟩
  exact p _ b' x j (hj.trans_le t)

end Space

end
end PaperII.CHFirst
