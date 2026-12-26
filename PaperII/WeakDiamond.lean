import Neutral.Mixed

/-! # Prediction on all nonzero countable limits

For the joint implication in Paper II it suffices that a common predictor cannot
write every key correctly on **all** nonzero countable limits when the powers
differ. Here the decoding relation can choose its witness freely for each key.

We prove this fragment directly, without the stationary version of weak
diamond. To remember a stream of reals take the countable closure under
successor shift and the operation sending each digit column to a stream of
codes for a witness. All initial entries in this closure fit in one real.
Transfinite induction then recovers all entries. At a limit the earlier
witness entries determine the corresponding digit by the local prediction
hypothesis. This also allows alphabets of size up to the continuum.
-/
namespace PaperII.WeakDiamond
open Moore Moore.Reading Neutral Cardinal Ordinal
open scoped Classical
noncomputable section

/-- Equality of witness histories fixes the current key bit at each limit. -/
def Local {X : Type} (F : Key → I → X) : Prop :=
  ∀ g h : Key, ∀ δ : I, AtLimit δ → (∀ i < δ, F g i = F h i) → (δ ∈ g ↔ δ ∈ h)

private def origin : I := Ordinal.ToType.mk ⟨0,omega_pos 1⟩

private theorem origin_le (i : I) : origin ≤ i :=
  (Ordinal.ToType.mk.le_symm_apply).mp (by
    change (⟨0,omega_pos 1⟩ : Set.Iio (ω₁ : Ordinal.{0})) ≤ i.toOrd
    exact (show (0 : Ordinal.{0}) ≤ i.toOrd.val from bot_le))

private def digit (u : I → Word) (n : ℕ) : Key := {i | u i n = true}

/-- One step in the countable family of transformations. -/
private def step {X : Type} (code : X ↪ Word) (F : Key → I → X) :
    Option ℕ → (I → Word) → (I → Word)
  | none, u => fun i => u (Order.succ i)
  | some n, u => fun i => code (F (digit u n) i)

private def trace {X : Type} (code : X ↪ Word) (F : Key → I → X)
    (g : Key) (s : List (Option ℕ)) : I → Word :=
  s.foldr (step code F) (fun i _ => decide (i ∈ g))

private theorem recover {X : Type} (code : X ↪ Word) (F : Key → I → X) (h : Local F) :
    Function.Injective (fun g : Key => fun s => trace code F g s origin) := by
  intro g t e
  have all (i : I) : ∀ s, trace code F g s i = trace code F t s i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro s
      rcases (origin_le i).eq_or_lt with rfl | l
      · exact congrFun e s
      by_cases lim : AtLimit i
      · funext n
        apply Bool.eq_iff_iff.mpr
        apply h (digit (trace code F g s) n) (digit (trace code F t s) n) i lim
        intro j ji
        exact code.injective (ih j ji (some n :: s))
      · have bad : ¬ ∀ j < i, ∃ k, j < k ∧ k < i :=
          fun a => lim (Check.limit_iff.mp ⟨⟨origin,l⟩,a⟩)
        obtain ⟨j,lj⟩ := not_forall.mp bad
        obtain ⟨ji,m⟩ := not_imp.mp lj
        have c : j ⋖ i := ⟨ji,fun k jk ki => m ⟨k,jk,ki⟩⟩
        have v : trace code F g s (Order.succ j) = trace code F t s (Order.succ j) :=
          ih j ji (none :: s)
        rwa [Order.succ_eq_of_covBy c] at v
  ext i
  have w : decide (i ∈ g) = decide (i ∈ t) := congrFun (all i []) 0
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp w

theorem transfer {X : Type} (small : #X ≤ 𝔠) (F : Key → I → X)
    (locality : ∀ g h : Key, ∀ δ : I, AtLimit δ → (∀ i < δ, F g i = F h i) →
      (δ ∈ g ↔ δ ∈ h)) : Cardinal.continuum.{0} = 2 ^ ℵ₁ := by
  obtain ⟨code⟩ := (le_def X Word).mp (small.trans_eq word_card.symm)
  have u := mk_le_of_injective (recover code F locality)
  rw [Key,mk_set,Branches.level_card,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,word_card] at u
  exact le_antisymm (power_le_power_left two_ne_zero (aleph0_le_aleph 1))
    (u.trans ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0))

/-- The witnesses need only be related to their keys. No global decoder or
canonical choice of a code for each key is required by the statement. -/
theorem relational {X : Type} (small : #X ≤ 𝔠) (R : Key → (I → X) → Prop)
    (total : ∀ g, ∃ f, R g f)
    (agreement : ∀ g h f k, R g f → R h k → ∀ δ : I, AtLimit δ →
      (∀ i < δ, f i = k i) → (δ ∈ g ↔ δ ∈ h)) : Cardinal.continuum.{0} = 2 ^ ℵ₁ := by
  choose F hF using total
  exact transfer small F fun g h => agreement g h _ _ (hF g) (hF h)

/-- Finite word alphabet of the manuscript. -/
theorem writer (R : Key → Writer → Prop) (total : ∀ g, ∃ f, R g f)
    (agreement : ∀ g h f k, R g f → R h k → ∀ δ : I, AtLimit δ →
      (∀ i < δ, f i = k i) → (δ ∈ g ↔ δ ∈ h)) : Cardinal.continuum.{0} = 2 ^ ℵ₁ :=
  relational (X := Piece) (mk_le_aleph0.trans aleph0_le_continuum) R total agreement

/-- With distinct powers, any binary prediction from earlier values
agrees with one fixed guessing sequence at a nonzero countable limit on
each input. This is the exact weakening of stationary guessing used here. -/
theorem guess {X : Type} (small : #X ≤ 𝔠) (gap : Cardinal.continuum.{0} < 2 ^ ℵ₁)
    (predict : ∀ δ : I, (Set.Iio δ → X) → Prop) :
    ∃ g : Key, ∀ f : I → X, ∃ δ : I, AtLimit δ ∧
      (δ ∈ g ↔ predict δ (fun j => f j.val)) := by
  by_contra fail
  apply gap.ne
  let R (g : Key) (f : I → X) := ∀ δ : I, AtLimit δ →
    ¬ (δ ∈ g ↔ predict δ (fun j => f j.val))
  apply relational small R
  · intro g
    by_contra no
    apply fail
    refine ⟨g,fun f => ?_⟩
    by_contra missed
    exact no ⟨f,fun δ l h => missed ⟨δ,l,h⟩⟩
  · intro g h f k a b δ l same
    have eq : (fun j : Set.Iio δ => f j.val) = (fun j => k j.val) :=
      funext (fun j => same j.val j.property)
    have w := a δ l
    have v := b δ l
    rw [eq] at w
    tauto

end
end PaperII.WeakDiamond
