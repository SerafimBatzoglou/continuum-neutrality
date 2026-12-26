import Neutral.OnePower
/-! Full-support closure via local lower bounds on names. The
argument uses all coordinates of the tail, including at limits. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

variable {J : Type} [LinearOrder J] [WellFoundedLT J] {A : J → Type}
abbrev Prefix (A : J → Type) (i : J) := ∀ j, j < i → A j
def front (f : ∀ j, A j) (i : J) : Prefix A i := fun j _ => f j
def before {i : J} (p : Prefix A i) {j : J} (l : j < i) : Prefix A j :=
  fun t m => p t (m.trans l)

structure Full (A : J → Type) where
  atStage : ∀ i, Prefix A i → Preorder (A i)
  down : ∀ i (p q : Prefix A i),
    (∀ j (m : j < i), (atStage j (before p m)).le (p j m) (q j m)) →
      ∀ x y, (atStage i q).le x y → (atStage i p).le x y

namespace Full
variable (t : Full A)
abbrev order : Preorder (∀ i, A i) where
  le p q := ∀ i, (t.atStage i (front p i)).le (p i) (q i)
  le_refl p i := (t.atStage i (front p i)).le_refl _
  le_trans p q s l h i := (t.atStage i (front p i)).le_trans _ _ _ (l i)
    (t.down _ _ (front q i) (fun j _ => l j) _ _ (h i))

def Local (t : Full A) (ρ : K) :=
  ∀ i q, @ShortClosed ρ (A i) (t.atStage i q)

variable {t} [∀ i, Nonempty (A i)] {a : Index ρ} (f : Iio a → ∀ i, A i)

def request (t : Full A) (i : J) (q : Prefix A i) : A i :=
  if e : ∃ x, ∀ k, (t.atStage i q).le x (f k i) then e.choose else Classical.arbitrary _

def lower (t : Full A) := (wellFounded_lt (α := J)).fix (C := A) (request f t)

theorem closed (c : Local t ρ) : @ShortClosed ρ _ t.order := by
  let _ := t.order
  intro a f d
  let g := lower f t
  suffices z : ∀ i k, (t.atStage i (front g i)).le (g i) (f k i) from ⟨g,fun k i => z i k⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let q := front g i
    have ok : ∃ x, ∀ k, (t.atStage i q).le x (f k i) := by
      apply c i q a (fun k => f k i)
      intro k l m
      exact t.down i q (front (f l) i) (fun j b => ih j b l) _ _ (d m i)
    have e : g i = request f t i q := WellFounded.fix_eq _ _ _
    rw [e]
    change ∀ k, (t.atStage i q).le _ (f k i)
    rw [request,dite_eq_left ok]
    exact ok.choose_spec

end Full
end
end Neutral.Adjust
