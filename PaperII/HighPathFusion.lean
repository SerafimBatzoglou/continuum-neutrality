import PaperII.HighPathOrder

/-!
# Countable fusion of master prefixes

The prefixes need only cover the coordinates in the hull. A move
answers one dense request by a name from the earlier prefix. At a
fixed coordinate, only finitely many moves are needed to compare the
fused condition with any earlier selected tail.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
variable {M : Set (Whole L)} {N : Set (Set (Whole L))}

structure Turn (W : Run L) (M : Set (Whole L)) (N : Set (Set (Whole L)))
    (A : Set (Stage θ)) where
  cond : Whole L
  master : Master W A M N cond
  tail : Tail W A M cond

structure Move (B : Set (Stage θ)) (D : Set (Whole L))
    (s : Turn W M N A) (t : Turn W M N C) : Prop where
  fixed : Agree A s.cond t.cond
  get : ∀ r, Le W C r t.cond →
    ∃ u, Le W B u r ∧ Agree (B \ A) u r ∧
    ∃ d ∈ D, t.tail.picks u d ∧ ∃ y, s.tail.picks u y ∧ Le W B d y

variable {J : ℕ → Set (Stage θ)} {D : ℕ → Set (Whole L)}
    {x : ∀ n, Turn W M N (J n)}

theorem coherent (mon : Monotone J) (m : ∀ n, Move B (D n) (x n) (x (n+1)))
    {a b : ℕ} (le : a ≤ b) : Agree (J a) (x a).cond (x b).cond := by
  induction b,le using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n l h => exact fun i k => (h i k).trans ((m n).fixed _ (mon l k))

theorem fuse (mon : Monotone J) (m : ∀ n, Move B (D n) (x n) (x (n+1))) :
    ∃ q, ∀ n, Agree (J n) q (x n).cond := by
  let f (j : Stage θ) : Letter L j :=
    if h : ∃ n, j ∈ J n then (x h.choose).cond.val j else none
  have e (n) (j) (l : j ∈ J n) : f j = (x n).cond.val j := by
    have h : ∃ n, j ∈ J n := ⟨n,l⟩
    rw [show f j = (x h.choose).cond.val j from dite_eq_left h]
    rcases le_total h.choose n with a|a
    · exact coherent mon m a _ h.choose_spec
    exact (coherent mon m a _ l).symm
  refine ⟨⟨f,?_,subset_univ _⟩,e⟩
  refine (countable_iUnion fun n => (x n).cond.small).mono ?_
  intro i k
  by_cases h : ∃ n, i ∈ J n
  · obtain ⟨n,l⟩ := h
    exact mem_iUnion.mpr ⟨n,fun z => k ((e n i l).trans z)⟩
  exact (k (dite_eq_right h)).elim

theorem fused_master (low : ∀ n, Lower (J n)) (sub : ∀ n, J n ⊆ B)
    (all : ∀ E ∈ N, Dense W B E → ∃ n, D n = E)
    (m : ∀ n, Move B (D n) (x n) (x (n+1)))
    (eq : ∀ n, Agree (J n) q (x n).cond)
    (cov : ∀ n, Covers (x n).tail B q) : Master W B M N q := by
  intro E k d t l
  obtain ⟨n,rfl⟩ := all E k d
  obtain ⟨u,a,_,y,b,c,_⟩ := (m n).get t ((l.sub (sub _)).trans ((eq _).le W (low _)))
  exact ⟨y,(x _).tail.known c,b,u,a,cov _ _ _ (a.trans l) c⟩

theorem fused_covers (v : Valid W B) (reg : Regular W B) (b : Lower B)
    (low : ∀ n, Lower (J n)) (sub : ∀ n, J n ⊆ B)
    (mon : Monotone J) (cover : ∀ y ∈ M, ∀ i ∈ used y.val, i ∈ B → ∃ n, i ∈ J n)
    (m : ∀ n, Move B (D n) (x n) (x (n+1)))
    (eq : ∀ n, Agree (J n) q (x n).cond) :
    ∀ n, Covers (x n).tail B q := by
  suffices ∀ i ∈ B, ∀ n t y, Le W B t q → (x n).tail.picks t y →
      (W i).le (t.view i) (y.view i) from fun n t y l e i k => this i k n t y l e
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro k
    have past (n t y) (l : Le W B t q) (e : (x n).tail.picks t y) :
        Le W (Iio i) t y := fun j a => ih j a (b i k a) n t y l e
    have finite (j : ℕ) (h : i ∈ J j) :
        ∀ n ≤ j, ∀ t y, Le W B t q → (x n).tail.picks t y →
          (W i).le (t.view i) (y.view i) := by
      intro n l
      induction l using Nat.decreasingInduction with
      | self => exact fun _ _ _ e => (x j).tail.below e i h
      | of_succ n _ step =>
        intro t y g e
        by_cases w : i ∈ J n
        · exact (x n).tail.below e i w
        apply reg i k t y (past n t y g e)
        intro a ha
        let r := paste (Iio i) a t
        have rt : Le W B r t := paste_le v (lower_io i) b ha
        have ri : r.val i = t.val i := ite_eq_right (show i ∉ Iio i from lt_irrefl i)
        obtain ⟨u,d,f,z,_,hz,y',hy',zy⟩ :=
          (m n).get r (((rt.trans g).sub (sub _)).trans ((eq _).le W (low _)))
        have ye := (x n).tail.single ((x n).tail.down ((d.trans rt).sub (sub n)) e) hy'
        subst y'
        have ui := (f _ ⟨k,w⟩).trans ri
        refine ⟨u,(d.sub (b i k)).trans ((paste_agree _ _ _).le W (lower_io _)),?_⟩
        rw [← ui]
        exact (W i).le_trans _ _ _ (step u z (d.trans (rt.trans g)) hz) (zy i k)
    intro n t y l e
    by_cases w : y.val i = none
    · change (W i).le (t.view i) (y.cut i,y.val i)
      rw [w]
      exact (v _ k).empty (past n t y l e).cut
    obtain ⟨j,a⟩ := cover y ((x n).tail.known e) i w k
    exact finite (max n j) (mon (le_max_right n j) a) n (le_max_left n j) t y l e

theorem fusion (v : Valid W B) (reg : Regular W B) (b : Lower B)
    (low : ∀ n, Lower (J n)) (sub : ∀ n, J n ⊆ B)
    (mon : Monotone J) (cover : ∀ y ∈ M, ∀ i ∈ used y.val, i ∈ B → ∃ n, i ∈ J n)
    (all : ∀ E ∈ N, Dense W B E → ∃ n, D n = E)
    (next : ∀ n, ∀ s : Turn W M N (J n), ∃ t : Turn W M N (J (n+1)), Move B (D n) s t)
    (s : Turn W M N (J 0)) :
    ∃ q, Agree (J 0) s.cond q ∧ Master W B M N q ∧ Covers s.tail B q := by
  choose f hf using next
  let X : ∀ n, Turn W M N (J n) := Nat.rec s f
  have ok : ∀ n, Move B (D n) (X n) (X (n+1)) := fun n => hf n (X n)
  obtain ⟨q,eq⟩ := fuse mon ok
  have c := fused_covers v reg b low sub mon cover ok eq
  exact ⟨q,(eq 0).symm,fused_master low sub all ok eq c,c 0⟩

end
end PaperII.HighPath
