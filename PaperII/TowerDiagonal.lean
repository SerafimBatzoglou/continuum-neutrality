import PaperII.TowerSuccessor

/-! # Coordinating a countable tower with countable supports

The critical case for simultaneous extension is when neither order
has a last element. Interleave a cofinal sequence of blocks of models
and an increasing sequence of cuts covering all their supports. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

variable {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
    {M : J → Model L}

omit [WellFoundedLT J] in
theorem Frame.cuts (f : Frame W T D ok K) (z : Chain ok K M)
    (a : Lower A) (ha : A ∈ spans (M ⊥)) (hb : B ∈ spans (M ⊥))
    (h : ¬ B ⊆ A) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j) :
    ∃ J : ℕ → Set (Stage θ), J 0 = A ∧ Monotone J ∧
      (∀ n, ∃ i ∈ ⋃ j, times (M j), i ∈ B ∧ J (n+1) = Iio i) ∧
      ∀ i ∈ ⋃ j, times (M j), i ∈ B → ∃ n, i ∈ J n := by
  let y := ⋃ j, times (M j)
  have count : y.Countable := countable_iUnion fun j => (f.closed _ (z.good j)).points
  obtain ⟨k,wk,fk,g⟩ := (f.closed _ (z.good ⊥)).sample A ha B hb h
  have u : k ∈ y := mem_iUnion.mpr ⟨⊥,wk⟩
  obtain ⟨z',hz⟩ := (count.mono (inter_subset_left (t := B))).exists_eq_range ⟨k,u,fk⟩
  have next (n : ℕ) : ∃ j ∈ y ∩ B, z' n < j := by
    have h : z' n ∈ y ∩ B := by rw [hz]; exact mem_range_self _
    obtain ⟨l,t⟩ := mem_iUnion.mp h.1
    obtain ⟨j,jt,jb,r⟩ := (f.closed _ (z.good l)).above _ t _ (z.mono bot_le hb) (lim _ h.2)
    exact ⟨j,⟨mem_iUnion.mpr ⟨l,jt⟩,jb⟩,r⟩
  choose w hw dw using next
  let b : ℕ → Stage θ := Nat.rec k fun n r => max r (w n)
  have mb : Monotone b := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have mem (n) : b n ∈ y ∩ B := by
    induction n with
    | zero => exact ⟨u,fk⟩
    | succ n ih =>
      change max (b n) (w n) ∈ y ∩ B
      rcases max_choice (b n) (w n) with e|e
      · rwa [e]
      rw [e]; exact hw n
  let J : ℕ → Set (Stage θ) := fun m => Nat.casesOn m A fun n => Iio (b n)
  refine ⟨J,rfl,monotone_nat_of_le_succ ?_,fun n => ⟨_,(mem n).1,(mem n).2,rfl⟩,?_⟩
  · rintro (_|n)
    · exact before_missing a g
    exact Iio_subset_Iio (mb (Nat.le_succ n))
  intro i t d
  obtain ⟨n,rfl⟩ := mem_range.mp (show i ∈ range z' by rw [← hz]; exact ⟨t,d⟩)
  exact ⟨n+2,(dw n).trans_le (le_max_right _ _)⟩


omit [WellFoundedLT J] in
theorem run_up (lim : ∀ i : J, ∃ j, i < j) (u : ℕ → J) :
    ∃ l : ℕ → J, l 0 = ⊥ ∧ StrictMono l ∧ (∀ n, u n ≤ l (n+1)) ∧ ∀ j, ∃ n, j < l n := by
  obtain ⟨v,hv⟩ := (countable_univ : (univ : Set J).Countable).exists_eq_range
    ⟨⊥,mem_univ _⟩
  choose g hg using lim
  let l : ℕ → J := Nat.rec ⊥ fun n i => g (max i (max (u n) (v n)))
  refine ⟨l,rfl,strictMono_nat_of_lt_succ (fun n => lt_of_le_of_lt (le_max_left _ _) (hg _)),
    fun n => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hg _).le,?_⟩
  intro j
  obtain ⟨n,rfl⟩ := mem_range.mp (show j ∈ range v by rw [← hv]; exact mem_univ _)
  exact ⟨n+1,lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hg _)⟩

structure Diagonal (W : Run L) (T : MasterTest L) (M : J → Model L)
    (B : Set (Stage θ)) (C : ℕ → Set (Stage θ)) (l : ℕ → J)
    (x w : ℕ → Whole L) : Prop where
  start : l 0 = ⊥
  asc : StrictMono l
  cover : ∀ j : J, ∃ n, j < l n
  mono : Monotone C
  lower : ∀ n, Lower (C n)
  sub : ∀ n, C n ⊆ B
  bound : ∀ n, ∀ i ∈ B, (x n).val i ≠ none → ∃ k, i ∈ C k
  equal : ∀ n, Agree (C n) (x n) (x (n+1))
  front : ∀ n, Moves W T (M '' Ico (l n) (l (n+1))) (C n) B (x n) (x (n+1))
  rest : ∀ n, Moves W T (M '' Ici (l (n+1))) (C n) (C (n+1)) (x (n+1)) (w n)

theorem Frame.diagonal (f : Frame W T D ok K) (z : Chain ok K M)
    (pieces : Pieces W T B M) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j) (last : ∀ i : J, ∃ j, i < j)
    (ih : ∀ i ∈ B, Across W T (Iio i) ok K)
    (hb : B ∈ spans (M ⊥)) (b : Lower B)
    (ha : A ∈ spans (M ⊥)) (a : Lower A) (ab : A ⊆ B) (h : ¬ B ⊆ A)
    (hp : p ∈ plans (M ⊥)) :
    ∃ C l x w, Diagonal W T M B C l x w ∧ C 0 = A ∧ x 0 = p := by
  obtain ⟨C,rfl,mon,info,cov⟩ := f.cuts z a ha hb h lim
  have sub (n) : Lower (C n) ∧ C n ⊆ B := by
    cases n with
    | zero => exact ⟨a,ab⟩
    | succ n =>
      obtain ⟨i,_,m,e⟩ := info n
      rw [e]
      exact ⟨lower_io _,b _ m⟩
  have exists_j (n) : ∃ j, C (n+1) ∈ spans (M j) := by
    obtain ⟨i,o,_,e⟩ := info n
    obtain ⟨j,g⟩ := mem_iUnion.mp o
    rw [e]
    exact ⟨j,(f.closed _ (z.good j)).known i g⟩
  choose u v using exists_j
  obtain ⟨l,l0,asc,lo,cof⟩ := run_up last u
  have known (n) : C n ∈ spans (M (l n)) := by
    cases n with
    | zero => rw [l0]; exact ha
    | succ n => exact z.mono (lo n) (v n)
  let Y (n : ℕ) := plans (M (l n))
  have next (n : ℕ) (y : Y n) : ∃ t : Y (n+1), Agree (C n) y.val t.val ∧
      Moves W T (M '' Ico (l n) (l (n+1))) (C n) B y.val t.val := by
    obtain ⟨q,k,e,o⟩ := f.remember_piece z pieces (asc (Nat.lt_succ_self n))
      (z.mono bot_le hb) (known n) (sub n).1 (sub n).2 y.property
    exact ⟨⟨q,k⟩,e,o⟩
  choose g hg using next
  let y : ∀ n, Y n := Nat.rec (motive := fun n => Y n) ⟨p,by unfold Y; rw [l0]; exact hp⟩ g
  let x := fun n => (y n).val
  have step (n) : ∃ t, Moves W T (M '' Ici (l (n+1))) (C n) (C (n+1)) (x (n+1)) t := by
    obtain ⟨i,_,m,e⟩ := info n
    have u : Across W T (C (n+1)) ok K := by rw [e]; exact ih i m
    exact tail_across u z _ (known _) _ (z.mono (asc.monotone (Nat.le_succ _)) (known n))
      (sub n).1 (mon (Nat.le_succ _)) _ (y (n+1)).property
  choose w hw using step
  refine ⟨C,l,x,w,⟨l0,asc,cof,mon,fun n => (sub n).1,fun n => (sub n).2,?_,
    fun n => (hg n (y n)).1,fun n => (hg n (y n)).2,hw⟩,rfl,rfl⟩
  intro n i o t
  exact cov i (mem_iUnion.mpr ⟨l n,(f.closed _ (z.good _)).support _ (y n).property t⟩) o

end
end PaperII.Towers
