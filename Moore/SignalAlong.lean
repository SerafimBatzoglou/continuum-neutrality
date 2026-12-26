import Moore.LabelAlong

/-!
# The positive signal only depends on the upper node

The four rows used in a test are independent of the lower node.
Consequently the ladder evaluated on a fixed set of rows suffices
for the positive signal equivalence at all relevant lower nodes.
-/

namespace Moore.Iteration.Label
open Moore.Traces Game.Forced Ordinal Reading Set
open scoped Classical
noncomputable section

variable {a b c : O} {X Y : Set c.ToType} {s : Set O}

def rows (a b : O) (Y : Set c.ToType) : Set O :=
  {otp Y ω₁,otp Y a,otp Y b,otp Y c}

theorem rows_finite (a b : O) (Y : Set c.ToType) : (rows a b Y).Finite :=
  (((finite_singleton _).insert _).insert _).insert _

theorem yes_congr {d f : Mark} (h : ∀ k ∈ rows a b Y, d k = f k)
    (hc : ω₁ < c) (u : Word) :
    Mark.Yes d a b hc X Y u ↔ Mark.Yes f a b hc X Y u := by
  have k (i) (m : i ∈ rows a b Y) : Mark.guess d i = Mark.guess f i := by
    funext n
    simp only [Mark.guess,h i m]
  have mu : otp Y ω₁ ∈ rows a b Y := by simp [rows]
  have lo : otp Y a ∈ rows a b Y := by simp [rows]
  have mid : otp Y b ∈ rows a b Y := by simp [rows]
  have hi : otp Y c ∈ rows a b Y := by simp [rows]
  simp only [Mark.Yes,Mark.Ready,Mark.Locks,Mark.Locked,Pass,oscillation,imageHeights,
    h _ mu,h _ lo,h _ mid,h _ hi,k _ mu,k _ lo,k _ mid,k _ hi]

universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
    (S : Skeleton A L B) {D : O → Signals A L} {i : O}
    (R : Presentation (S.language D) i)
    {t : Table (Cond _ R)} {C E : LadderTable}

theorem marks_row {k : O} (mem : k ∈ s) (p : Plan A L) :
    marks S R (trimmed s C t) p k = marks S R t p k := by
  funext n j
  apply propext
  constructor
  · rintro ⟨δ,l,rfl,rfl,q,qp,m⟩
    rw [on_row mem] at m
    exact ⟨δ,l,rfl,rfl,q,qp,m⟩
  rintro ⟨δ,l,rfl,rfl,q,qp,m⟩
  exact ⟨δ,l,rfl,rfl,q,qp,by rw [on_row mem]; exact m⟩

theorem read_rows {G : Set (Cond _ R)} (dir : DirectedOn (· ≥ ·) G)
    (ev : Log.TableMatches G E (decisions (trimmed s C t)))
    (sub : rows a b Y ⊆ s) (hc : ω₁ < c)
    (cnt : Y.Countable) (pair : PairOK E a b X Y) (u : Word) :
    S.Positive (Order.succ i) (imageOf S R G)
      (fun p => Mark.Yes (marks S R t p) a b hc X Y u) ↔ Pass E a b hc X Y u := by
  have eq : (fun p => Mark.Yes (marks S R (trimmed s C t) p) a b hc X Y u) =
      (fun p => Mark.Yes (marks S R t p) a b hc X Y u) :=
    funext fun p => propext (yes_congr (fun k m => marks_row S R (sub m) p) hc u)
  rw [← eq]
  exact read_signal S R dir ev hc cnt pair u

end
end Moore.Iteration.Label
