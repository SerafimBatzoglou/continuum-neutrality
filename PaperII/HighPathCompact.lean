import PaperII.HighPathUltra

/-!
# Uniform compactness of the four-row readings

Locking an initial segment of each row suffices simultaneously for
every lower node included in one fixed bounded node. Hence a uniform
positive answer on the limiting family already holds at a finite stage.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}
open Neutral.Long
namespace Menu
variable {n m j : ℕ}

variable {D : Set (Set P)} {z : Approx p D} {T : Book P} (d : Diary T K Y z)
open Filter

variable {A : ℕ → Raw} {f : Raw} {w : ℕ → Word}

theorem fixed (conv : ∀ η ∈ rows K Y, ∀ k, ∀ᶠ j in (U : Filter ℕ),
    ladder (A j) η k = ladder f η k) (η : O) (r : η ∈ rows K Y) (n : ℕ) :
    ∀ᶠ j in (U : Filter ℕ), Deck.Agree (ladder (A j)) (ladder f) η n :=
  (Set.finite_Iio n).eventually_all.mpr fun k _ => conv η r k

theorem images (conv : ∀ η ∈ rows K Y, ∀ k, ∀ᶠ j in (U : Filter ℕ),
    ladder (A j) η k = ladder f η k)
    (h : ∀ j, admits T K Y (z.point j) n j (A j))
    (e : Possible d n f) (l : O) (r : otp Y l ∈ rows K Y) (m : CutBound X Y l) :
    ∀ᶠ j in (U : Filter ℕ), ∀ Z ⊆ X, ∀ t,
      imageHeights (ladder (A j)) Z Y l t = imageHeights (ladder f) Z Y l t := by
  obtain ⟨y,hy,v⟩ := m
  obtain ⟨k,t⟩ := Deck.lock (e _ r).1 (rank_lt hy)
  filter_upwards [fixed conv _ r k] with j b
  intro Z z w
  ext i
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun hx => ?_
  have u : otp Y x.toOrd.val ≤ otp Y y.toOrd.val :=
    type_mono (fun _ a => ⟨a.1,a.2.trans (v x ⟨z hx.1,hx.2⟩)⟩ :
      proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)
  rw [t k le_rfl _ (h j _ r).1 b _ u]

theorem pass_limit (e : Possible d n f) (conv : ∀ η ∈ rows K Y, ∀ k,
    ∀ᶠ j in (U : Filter ℕ), ladder (A j) η k = ladder f η k)
    (h : ∀ j, admits T K Y (z.point j) n j (A j))
    (v : ∀ j, chooses T Y (z.point j) j (w j))
    (l : Ahead a b X Y) : ∀ᶠ j in (U : Filter ℕ), ∀ Z ⊆ X,
      Pass (ladder f) a b K.mu Z Y d.w → Pass (ladder (A j)) a b K.mu Z Y (w j) := by
  have r : otp Y ω₁ ∈ rows K Y := by simp [rows]
  have g := (e _ r).1
  obtain ⟨k,t⟩ := Deck.lock g l.height
  let H := height (ladder f (otp Y ω₁)) (otp X ω₁)
  have wl : ∀ᶠ j in (U : Filter ℕ), ∀ i < H, w j i = d.w i :=
    (Set.finite_Iio H).eventually_all.mpr fun i _ => word_limit d v i
  filter_upwards [fixed conv _ r k,wl,
      images d conv h e _ (by simp [rows]) l.first,
      images d conv h e _ (by simp [rows]) l.second,
      images d conv h e _ (by simp [rows]) l.third] with j q wl t₁ t₂ t₃
  intro Z s good i hi
  have z' : otp Z ω₁ ≤ otp X ω₁ :=
    type_mono (fun _ a => ⟨s a.1,a.2⟩ : proj Z ω₁ ⊆ proj X ω₁)
  have eq := t _ le_rfl _ (h j _ r).1 q _ z'
  rw [eq] at hi
  have m : i < H :=
    (lt_height_iff g.1.monotone (g.2.2 _ l.height) _).mpr
      (((lt_height_iff g.1.monotone (g.2.2 _ (z'.trans_lt l.height)) _).mp hi).trans_le z')
  simpa only [Reading.oscillation,eq,t₁ Z s,t₂ Z s,t₃ Z s,wl i m] using good i hi


variable (T K)

def trial (Y : Set c.ToType) (n : ℕ) (Z : Set c.ToType) :=
  Value.close (test T K Y n Z)

theorem holds {Z : Set c.ToType} (j : ℕ) (l : ∀ f, admits T K Y p n j f →
    ∀ w, chooses T Y p j w → Pass (ladder f) a b K.mu Z Y w) :
    (trial K T Y n Z).atCond p :=
  fun q g => ⟨q,le_rfl,monotone T g le_rfl ⟨j,l⟩⟩

def demand : Demand P K where
  test := trial K T
  more _ _ _ l _ _ h q t := by
    obtain ⟨r,g,e⟩ := h q t
    exact ⟨r,g,monotone T le_rfl l e⟩
  prepare Y y n p := by
    refine ⟨_,countable T K Y,dense T K Y p,?_⟩
    intro D h z
    obtain ⟨d⟩ := diary T h z
    by_cases e : Nonempty {f // Possible d n f}
    · right
      refine ⟨_,e,_,d.w,family d n y,?_⟩
      intro X l g u
      by_contra! t
      have fail (j : ℕ) : ∃ Z, InitialMu Z ∧ ↑g ⊆ Z ∧ Z ⊆ X ∧
          ∃ f, admits T K Y (z.point j) n j f ∧
          ∃ w, chooses T Y (z.point j) j w ∧ ¬ Pass (ladder f) a b K.mu Z Y w := by
        obtain ⟨Z,i,o,s,b⟩ := t j
        refine ⟨Z,i,o,s,?_⟩
        by_contra! a
        exact b (holds K T j a)
      choose Z i o s A H w W bad using fail
      obtain ⟨f,v,conv⟩ := possible_limit d y H
      obtain ⟨j,b⟩ := (pass_limit d v conv H W l).exists
      exact bad j (b _ (s j) (u _ (i j) (o j) (s j) ⟨f,v⟩))
    left
    by_contra! t
    have fail (j : ℕ) : ∃ f, admits T K Y (z.point j) n j f := by
      obtain ⟨Z,_,b⟩ := t j
      by_contra! a
      exact b (holds K T j fun f h => (a f h).elim)
    choose A H using fail
    obtain ⟨f,v,_⟩ := possible_limit d y H
    exact e ⟨⟨f,v⟩⟩


end Menu

end NamedGame

end
end PaperII.HighPath
