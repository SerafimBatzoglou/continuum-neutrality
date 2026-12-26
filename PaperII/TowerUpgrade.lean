import PaperII.TowerDiagonal

/-! # A uniform plan through a tower without a last member

Each block of models supplies an extension all the way to the end
of the order. Only a growing prefix is committed before the next
block. For the final comparison, work upward in the forcing order's
coordinates, and at a fixed coordinate work backwards through
finitely many blocks from a cut that already contains it. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

variable {J : Type} [LinearOrder J] [OrderBot J] {M : J → Model L}
  {Z : ℕ → Set (Stage θ)} {l : ℕ → J} {x w : ℕ → Whole L}

namespace Diagonal
open Hull.Context

structure Track (W : Run L) (T : MasterTest L) (M : J → Model L)
    (Z : ℕ → Set (Stage θ)) (l : ℕ → J) (x : ℕ → Whole L) (q : Whole L) : Prop where
  master : ∀ n j, l n ≤ j → T (M j) (Z n) q
  below : ∀ n, Le W (Z n) q (x n)

theorem trace (g : Diagonal W T M B Z l x w) (down : Down W T)
    (u : ∀ m ∈ range M, T m (Z 0) r) (e : Le W (Z 0) r (x 0))
    (eq : ∀ n, Agree (Z n) q (build Z w r n)) : Track W T M Z l x q := by
  have step (n) : (∀ j, l n ≤ j → T (M j) (Z n) (build Z w r n)) ∧
      Le W (Z n) (build Z w r n) (x n) := by
    induction n with
    | zero => exact ⟨fun j _ => u _ (mem_range_self _),e⟩
    | succ n ih =>
      have t := g.rest n _ (by
        rintro _ ⟨j,h,rfl⟩
        exact ih.1 j ((g.asc.monotone (Nat.le_succ _)).trans h))
        (ih.2.trans ((g.equal n).le _ (g.lower n)))
      exact ⟨fun j h => t.1 _ ⟨j,h,rfl⟩,t.2⟩
  exact ⟨fun n j h => down ((step n).1 j h) ((eq n).le W (g.lower n)),
    fun n => ((eq n).le W (g.lower n)).trans (step n).2⟩

theorem apply_front (g : Diagonal W T M B Z l x w) (s : Track W T M Z l x q)
    (n : ℕ) :
    (∀ m ∈ M '' Ico (l n) (l (n+1)), T m B (paste (Z n) q (x (n+1)))) ∧
      Le W B (paste (Z n) q (x (n+1))) (x n) :=
  g.front n q (by rintro _ ⟨j,h,rfl⟩; exact s.master _ j h.1) (s.below n)

theorem compare (g : Diagonal W T M B Z l x w) (s : Track W T M Z l x q)
    (cd : Coded W D) (b : Lower B) (d : B ⊆ D) :
    ∀ n, Le W B q (x n) := by
  suffices ∀ i ∈ B, ∀ n, (W i).le (q.view i) ((x n).view i) from
    fun n i o => this i o n
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    have lt (n) : Le W (Iio i) q (x n) := fun j o => ih j o (b i m o) n
    let P (n : ℕ) := (W i).le (q.view i) ((x n).view i)
    have back (n) (h : P (n+1)) : P n := by
      by_cases k : i ∈ Z n
      · exact s.below n i k
      have t := cd.paste ((b i m).trans d) (g.lower n) (lower_io i)
        (Le.self _ _ q) (lt (n+1))
      exact (W i).le_trans _ _ _ (cd.rebase (d m) h t (ite_eq_right k))
        ((g.apply_front s n).2 i m)
    intro n
    by_cases k : (x n).val i = none
    · change (W i).le (q.view i) ((x n).cut i,(x n).val i)
      rw [k]
      exact (cd.valid _ (d m)).empty (lt n).cut
    obtain ⟨r,u⟩ := g.bound n i m k
    have t (v : ℕ) (l : n ≤ v) : P v → P n := by
      induction v,l using Nat.le_induction with
      | base => exact id
      | succ v _ ih => exact fun f => ih (back v f)
    exact t (max n r) (le_max_left _ _) (s.below _ i (g.mono (le_max_right _ _) u))

theorem fuse (g : Diagonal W T M B Z l x w) (cd : Coded W D) (down : Down W T)
    (b : Lower B) (d : B ⊆ D) : ∃ t, Moves W T (range M) (Z 0) B (x 0) t := by
  obtain ⟨t,_,h⟩ := fused g.mono w (x 0)
  refine ⟨t,?_⟩
  intro r m e
  have s := g.trace down m e (h r)
  have le := g.compare s cd b d
  refine ⟨?_,le 0⟩
  rintro _ ⟨j,rfl⟩
  have ex : ∃ n, j < l n := g.cover j
  have k := Nat.find_spec ex
  have min : ∀ n < Nat.find ex, ¬ j < l n := fun _ => Nat.find_min ex
  cases eq : Nat.find ex with
  | zero => rw [eq,g.start] at k; exact (not_lt_bot k).elim
  | succ n =>
    rw [eq] at k min
    have y : l n ≤ j := le_of_not_gt (min n (Nat.lt_succ_self n))
    exact down ((g.apply_front s n).1 _ ⟨j,⟨y,k⟩,rfl⟩)
      (cd.paste d (g.lower n) b (Le.self _ _ _) (le (n+1)))

end Diagonal

theorem Frame.limit (f : Frame W T D ok K) (b : Lower B) (d : B ⊆ D)
    (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, Across W T (Iio i) ok K) : Across W T B ok K := by
  apply across_of_pieces
  intro J _ _ _ _ M z pieces
  by_cases last : ∀ i : J, ∃ j, i < j
  · intro hb A ha a ab p hp
    by_cases h : B ⊆ A
    · rw [Subset.antisymm h ab]
      exact ⟨p,f.equal a _⟩
    obtain ⟨C,l,x,w,g,rfl,rfl⟩ := f.diagonal z pieces lim last ih hb b ha a ab h hp
    exact g.fuse f.code f.down b d
  push Not at last
  obtain ⟨j,h⟩ := last
  exact f.final_model z b d pieces j h

theorem Frame.all (f : Frame W T D ok K) (b : Lower B) (d : B ⊆ D) :
    Across W T B ok K := by
  have build (A) (u : A ⊆ B) (a : Lower A)
      (ih : ∀ i ∈ A, Across W T (Iio i) ok K) : Across W T A ok K := by
    by_cases h : ∀ i ∈ A, ∃ j ∈ A, i < j
    · exact f.limit a (u.trans d) h ih
    push Not at h
    obtain ⟨i,m,g⟩ := h
    have e : A = Iic i := by
      apply Subset.antisymm (fun j l => g j l)
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a i m k
      exact m
    subst A
    exact f.next (u.trans d) (ih i m)
  apply build B Subset.rfl b
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    exact build _ (b i m) (lower_io _) (fun j l => ih j l (b i m l))

theorem tower_upgrade (c : Coded W D) (d : Down W T) (a : Individual W T D)
    (b : ∀ i ∈ D, Coordinate W T i) : Upgrade W D T := by
  obtain ⟨ok,K,o,k,f⟩ := frame c d a b
  refine ⟨ok,K,o,k,?_⟩
  intro J _ _ _ _ M z A ha B hb low lo ab bd p hp
  obtain ⟨q,w⟩ := f.all lo bd M z hb A ha low ab p hp
  refine ⟨q,?_⟩
  intro r h l
  have t := w r (by rintro _ ⟨j,rfl⟩; exact h j) l
  exact ⟨fun j => t.1 _ (mem_range_self _),c.paste bd low lo ((paste_agree A r q).le W low) t.2⟩

end
end PaperII.Towers
