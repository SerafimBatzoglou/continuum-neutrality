import Moore.Projection

/-!
# The hull game on the three ordinal cuts

The game is played before collapsing cardinals. The assumptions on sizes
are cofinality inequalities, imposed only where the game is used.
-/
namespace Moore.Game
open Moore.Reading Set Ordinal

variable {a b c : O} {W : Set (Set c.ToType)} {Y : Set c.ToType} {ι : Type}

structure Cuts (a b c : O) : Prop where
  mu : ω₁ < c
  a_le : a ≤ c
  b_le : b ≤ c
  sizes : Sizes a.ToType b.ToType c.ToType

namespace Cuts
variable (K : Cuts a b c) (F : Selection W)

noncomputable def dom (Y : Set c.ToType) : Domain a.ToType b.ToType c.ToType where
  mu := up K.mu.le ⁻¹' Y
  a := up K.a_le ⁻¹' Y
  b := up K.b_le ⁻¹' Y
  c := up (le_refl c) ⁻¹' Y

noncomputable def pins (ν : I) (x : Set a.ToType) (y : Set b.ToType) (z : Set c.ToType) :
    Set c.ToType :=
  up K.mu.le '' Iio ν ∪ (up K.a_le '' x ∪ up K.b_le '' y ∪ up (le_refl c) '' z)

theorem pins_mono {ν ν' : I} {x x' : Set a.ToType} {y y' : Set b.ToType}
    {z z' : Set c.ToType} (h : ν ≤ ν') (hx : x ⊆ x') (hy : y ⊆ y') (hz : z ⊆ z') :
    K.pins ν x y z ⊆ K.pins ν' x' y' z' :=
  union_subset_union (image_mono (Iio_subset_Iio h))
    (union_subset_union (union_subset_union (image_mono hx) (image_mono hy)) (image_mono hz))

theorem pins_small {x : Set a.ToType} {y : Set b.ToType} {z : Set c.ToType}
    (hx : x.Finite) (hy : y.Finite) (hz : z.Finite) :
    Small (fun ν => K.pins ν x y z) := by
  refine ⟨fun ν => ((Branches.initial_countable ν).image _).union
    (((hx.image _).union (hy.image _)).union (hz.image _)).countable,?_⟩
  rintro ν hl p (⟨i,hi,rfl⟩|h)
  · obtain ⟨j,hij,hj⟩ := hl.2 i hi
    exact ⟨j,hj,Or.inl ⟨i,hij,rfl⟩⟩
  · obtain ⟨j,hj⟩ := hl.1
    exact ⟨j,hj,Or.inr h⟩

private theorem small_up {k : O} (h : k ≤ c) {T : I → Set c.ToType} (hs : Small T) :
    Small (fun ν => up h ⁻¹' T ν) :=
  ⟨fun ν => (hs.count ν).preimage (up_mono h).injective,
    fun ν hl p hp => hs.cont ν hl (up h p) hp⟩

noncomputable def game : Hull a.ToType b.ToType c.ToType where
  mu ν x y z := up K.mu.le ⁻¹' F.hull (K.pins ν x y z)
  a ν x y z := up K.a_le ⁻¹' F.hull (K.pins ν x y z)
  b ν x y z := up K.b_le ⁻¹' F.hull (K.pins ν x y z)
  c ν x y z := up (le_refl c) ⁻¹' F.hull (K.pins ν x y z)
  small := by
    intro x y z hx hy hz
    have hs := F.hull_small (K.pins_small hx hy hz)
      (fun _ _ h => K.pins_mono h Subset.rfl Subset.rfl Subset.rfl)
    exact ⟨small_up _ hs,small_up _ hs,small_up _ hs,small_up _ hs⟩

theorem extensive : Extensive (K.game F) := by
  constructor
  · intro ν x y z i hi
    exact F.extendsHull (K.pins ν x y z) (Or.inl ⟨i,hi,rfl⟩)
  · intro ν x y z i hi
    exact F.extendsHull (K.pins ν x y z) (Or.inr (Or.inl (Or.inl ⟨i,hi,rfl⟩)))
  · intro ν x y z i hi
    exact F.extendsHull (K.pins ν x y z) (Or.inr (Or.inl (Or.inr ⟨i,hi,rfl⟩)))
  · intro ν x y z i hi
    exact F.extendsHull (K.pins ν x y z) (Or.inr (Or.inr ⟨i,hi,rfl⟩))
  · intro ν x y z p q r
    have h := F.hull_mono (K.pins_mono (le_refl ν)
      (subset_insert p x) (subset_insert q y) (subset_insert r z))
    exact ⟨preimage_mono h,preimage_mono h,preimage_mono h,preimage_mono h⟩

theorem strategy_exists : Nonempty (Strategy (K.game F)) := strategy _ K.sizes

theorem pins_sub (hy : InitialMu Y) {ν : I} (hν : ν ∈ (K.dom Y).mu)
    {s} (hs : (K.dom Y).Built s) :
    K.pins ν s.1.pts s.2.1.pts s.2.2.pts ⊆ Y := by
  have hl : (up K.mu.le ν).toOrd.val < otp Y ω₁ :=
    (hy.2 _ (up_mem K.mu.le hν).2).mp hν
  have hp : s.1.pts ⊆ (K.dom Y).a ∧ s.2.1.pts ⊆ (K.dom Y).b ∧ s.2.2.pts ⊆ (K.dom Y).c := by
    induction hs with
    | initial => exact ⟨empty_subset _,empty_subset _,empty_subset _⟩
    | next _ _ hp _ ih => exact ⟨insert_subset hp.1 ih.1,insert_subset hp.2.1 ih.2.1,
        insert_subset hp.2.2 ih.2.2⟩
  rintro _ (⟨i,hi,rfl⟩|((⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩))
  · have hlt : (up K.mu.le i).toOrd.val < otp Y ω₁ :=
      lt_trans (ToType.mk.symm.strictMono (up_mono K.mu.le hi)) hl
    exact (hy.2 _ (hlt.trans hy.1)).mpr hlt
  · exact hp.1 hi
  · exact hp.2.1 hi
  · exact hp.2.2 hi

theorem internal (hy : InitialMu Y) (closed : ∀ t : Finset c.ToType, ↑t ⊆ Y → F.pick t ⊆ Y) :
    Internal (K.game F) (K.dom Y) := by
  intro ν hν s hs
  have sub : F.hull (K.pins ν s.1.pts s.2.1.pts s.2.2.pts) ⊆ Y := by
    rintro _ ⟨t,ht,hp⟩
    exact closed t (ht.trans (K.pins_sub hy hν hs)) hp
  exact ⟨preimage_mono sub,preimage_mono sub,preimage_mono sub⟩

/-- Ladders need only exist on the four upper order types. -/
structure Ladders (a b : O) (Y : Set c.ToType) (D : ι → LadderTable) : Prop where
  mu : ∀ t, LadderAt (D t) (otp Y ω₁)
  a : ∀ t, LadderAt (D t) (otp Y a)
  b : ∀ t, LadderAt (D t) (otp Y b)
  c : ∀ t, LadderAt (D t) (otp Y c)

noncomputable def scales {D : ι → LadderTable} (hy : InitialMu Y) (hl : Ladders a b Y D) :
    Heights ι (K.dom Y) where
  mu := scaleMu K.mu.le D hy hl.mu
  a := scale K.a_le D hl.a
  b := scale K.b_le D hl.b
  c := scale (le_refl c) D hl.c

/-- Simultaneous success on one intermediate hull. -/
theorem intermediate [Finite ι] {S : Strategy (K.game F)} (J : Inside S (K.dom Y))
    (hy : InitialMu Y) (closed : ∀ t : Finset c.ToType, ↑t ⊆ Y → F.pick t ⊆ Y)
    {D : ι → LadderTable} (hl : Ladders a b Y D) (u : ℕ → Bool) :
    ∃ ν ∈ (K.dom Y).mu, ∃ s, (K.dom Y).Built s ∧
      let X := F.hull (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)
      InitialMu X ∧ otp X ω₁ < otp Y ω₁ ∧ ∀ t, Pass (D t) a b K.mu X Y u := by
  obtain ⟨ν,hν,s,hs,hμ,hp⟩ := simultaneous K.sizes (K.extensive F) J
    (K.internal F hy closed) (K.scales hy hl) u
  let X := F.hull (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)
  obtain ⟨hx,he⟩ := mu_eq K.mu.le (X := X) hμ
  refine ⟨ν,hν,s,hs,hx,?_,?_⟩
  · have hv := (hy.2 _ (up_mem K.mu.le hν).2).mp hν
    rw [up_val] at hv
    exact he.trans_lt hv
  intro t k hk
  change k < height (D t (otp Y ω₁)) (otp X ω₁) at hk
  rw [he] at hk
  let n := height (D t (otp Y ω₁)) (otp X ω₁)
  change Scan.read (imageHeights (D t) X Y a n) (imageHeights (D t) X Y b n)
    (imageHeights (D t) X Y c n) k = some (u k)
  rw [← image_eq K.a_le,← image_eq K.b_le,← image_eq (le_refl c)]
  unfold n
  rw [he]
  exact hp t k hk

end Cuts
end Moore.Game
