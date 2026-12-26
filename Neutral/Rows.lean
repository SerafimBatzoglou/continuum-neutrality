import Neutral.Envelope
/-! Four rows of ladders with finitely many possibilities per coordinate
and a common index for reaching each prescribed ordinal. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
noncomputable section
variable {ι : Type} {D : ι → LadderTable} {η a b c k : O} {Y : Set c.ToType}

structure Row (D : ι → LadderTable) (η : O) : Prop where
  good : ∀ t, LadderAt (D t) η
  finite : ∀ n, (range fun t => D t η n).Finite
  reach : ∀ ξ < η, ∃ n, ∀ t, ξ ≤ D t η n

namespace Row
variable (R : Row D η)
include R

theorem bound {ξ : O} (h : ξ < η) : BddAbove (range fun t => height (D t η) ξ) := by
  obtain ⟨k,p⟩ := R.reach _ h
  refine ⟨k,?_⟩
  rintro _ ⟨t,rfl⟩
  exact le_of_not_gt fun l => (p t).not_gt
    ((lt_height_iff (R.good t).1.monotone ⟨k,p t⟩ k).mp l)

theorem grow [Nonempty ι] (k : ℕ) : ∃ ξ < η, ∀ t, k < height (D t η) ξ := by
  obtain ⟨_,⟨⟨u,rfl⟩,max⟩⟩ := (R.finite (k+1)).exists_maximalFor id _ (range_nonempty _)
  have h := (R.good u).2.1 (k+1)
  refine ⟨_,h,fun t => (lt_height_iff (R.good t).1.monotone ((R.good t).2.2 _ h) k).mpr ?_⟩
  apply ((R.good t).1 (Nat.lt_succ_self k)).trans_le
  exact (le_total _ _).elim id (max (mem_range_self t))

omit R in
theorem projected [Nonempty ι] (P : Row D (otp Y k)) (h : k ≤ c) :
    Uniform (scale h D P.good) := by
  constructor
  · intro x hx
    exact P.bound (rank_lt (up_mem h hx))
  · intro n
    obtain ⟨ξ,l,g⟩ := P.grow n
    obtain ⟨x,e⟩ := typein_surj (α := ↥(proj Y k)) LT.lt l
    obtain ⟨y,hy⟩ := up_onto h x.property.2
    refine ⟨y,?_,?_⟩
    · change up h y ∈ Y
      rw [hy]
      exact x.property.1
    · intro i
      change n < height (D i (otp Y k)) (otp Y (up h y).toOrd.val)
      rw [hy,← rank_eq x,e]
      exact g i

omit R in
theorem lower [Nonempty ι] (P : Row D (otp Y ω₁)) (h : ω₁ ≤ c) (hy : InitialMu Y) :
    Uniform (scaleMu h D hy P.good) := by
  constructor
  · intro x hx
    have l := (hy.2 _ (up_mem h hx).2).mp hx
    rw [up_val] at l
    exact P.bound l
  · intro n
    obtain ⟨ξ,l,g⟩ := P.grow n
    let i : I := ToType.mk ⟨ξ,l.trans hy.1⟩
    have e : i.toOrd.val = ξ := by simp [i,ToType.toOrd]
    refine ⟨i,?_,?_⟩
    · apply (hy.2 _ ((up_val h i).trans_lt (e.trans_lt (l.trans hy.1)))).mpr
      rw [up_val,e]
      exact l
    · intro t
      change n < height (D t (otp Y ω₁)) i.toOrd.val
      rw [e]
      exact g t
end Row

structure Family (D : ι → LadderTable) (a b : O) (Y : Set c.ToType) : Prop where
  mu : Row D (otp Y ω₁)
  a : Row D (otp Y a)
  b : Row D (otp Y b)
  c : Row D (otp Y c)

theorem Family.ladders (P : Family D a b Y) : Cuts.Ladders a b Y D :=
  ⟨P.mu.good,P.a.good,P.b.good,P.c.good⟩

theorem Family.control [Nonempty ι] (P : Family D a b Y) (K : Cuts a b c)
    (hy : InitialMu Y) : Control (K.scales hy P.ladders) :=
  ⟨P.mu.lower _ hy,P.a.projected _,P.b.projected _,P.c.projected _⟩

variable {W : Set (Set c.ToType)}

theorem intermediate [Nonempty ι] (K : Cuts a b c) (F : Selection W) {S : Strategy (K.game F)} (J : Inside S (K.dom Y))
    (hy : InitialMu Y) (closed : ∀ t : Finset c.ToType, ↑t ⊆ Y → F.pick t ⊆ Y)
    {D : ι → LadderTable} (P : Family D a b Y) (u : ℕ → Bool) :
    ∃ ν ∈ (K.dom Y).mu, ∃ s, (K.dom Y).Built s ∧
      let X := F.hull (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)
      InitialMu X ∧ otp X ω₁ < otp Y ω₁ ∧ ∀ t, Pass (D t) a b K.mu X Y u := by
  obtain ⟨ν,hν,s,hs,hμ,hp⟩ := Control.simultaneous K.sizes (K.extensive F) J
    (K.internal F hy closed) (K.scales hy P.ladders) (P.control K hy) u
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

end
end Neutral.Compact
