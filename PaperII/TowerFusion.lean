import PaperII.TowerContext

/-! # Joining the successive demands into one uniform lower bound

The intervals of the increasing sequence of cuts cover the supports
of all plans from the first model. Between each two cuts the extension
is made master for all future demands. -/
namespace PaperII.Towers.Hull
open Set Neutral.Long PaperII.HighPath
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L} {m : Hull W}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {X : Type} [Preorder X] {s : Context m D X}
namespace Context

structure State (s : Context m D X) (A : Set (Stage θ)) where
  G : Set (Whole L)
  ok : m.Filter A G
  p : Whole L
  member : p ∈ G
  stage : X

structure AdvancesTo (B : Set (Stage θ)) (E : Set (Whole L))
    (u : State s A) (v : State s C) : Prop where
  dense : v.p ∈ E
  step : Le W B v.p u.p
  earlier : v.p ∈ u.G
  grows : u.stage ≤ v.stage
  respond : ∀ z, v.stage ≤ z → ∃ w, ∀ r, Bounds W A u.G r → s.master u.stage z A r →
    Bounds W C v.G (paste A r w) ∧ s.master v.stage z C (paste A r w)

theorem advance (ab : A ⊆ C) (cb : C ⊆ B) (bd : B ⊆ D) (u : A ∈ m.spans)
    (w : B ∈ m.spans) (t : C ∈ m.spans) (a : Lower A) (b : Lower B) (c : Lower C)
    (v : Valid W B) {E : Set (Whole L)} (e : E ∈ m.dense) (d : Dense W B E)
    (ih : Reach s C) (x : State s A) :
    ∃ y : State s C, AdvancesTo B E x y := by
  obtain ⟨p,h,k,l⟩ := x.ok.next x.member v a b (ab.trans cb) u w e d
  obtain ⟨y,f,G,o,j,q,m,r,g⟩ := ih A u a ab x.G x.ok p h x.stage
  exact ⟨⟨G,o,p,j,y⟩,k,l,h,f,fun _ z =>
    improve z a c ab (cb.trans bd) u t f h m r g⟩

variable {J : ℕ → Set (Stage θ)} {Z : ℕ → Set (Whole L)}
  {x : ∀ n, State s (J n)}

def generated (B : Set (Stage θ)) (x : ∀ n, State s (J n)) : Set (Whole L) :=
  {y ∈ m.plans | ∃ n, Le W B (x n).p y}

theorem generated_ok (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (all : ∀ E ∈ m.dense, Dense W B E → ∃ n, Z n = E) :
    m.Filter B (generated B x) ∧ (x 0).p ∈ generated B x := by
  have later {j k : ℕ} (h : j ≤ k) : Le W B (x k).p (x j).p := by
    induction k,h using Nat.le_induction with
    | base => exact Le.self _ _ _
    | succ k _ ih => exact (path k).step.trans ih
  have kept (n : ℕ) : (x n).p ∈ generated B x :=
    ⟨(x n).ok.sub (x n).member,n,Le.self _ _ _⟩
  refine ⟨⟨fun _ h => h.1,?_,?_,?_⟩,kept 0⟩
  · rintro _ ⟨_,j,h⟩ _ ⟨_,k,g⟩
    exact ⟨_,kept (max j k),(later (le_max_left ..)).trans h,(later (le_max_right ..)).trans g⟩
  · rintro _ ⟨_,j,h⟩ y m l
    exact ⟨m,j,h.trans l⟩
  intro E a d
  obtain ⟨i,rfl⟩ := all E a (fun p => by
    obtain ⟨y,l,h⟩ := d p
    exact ⟨y,h,l⟩)
  exact ⟨_,kept (i+1),(path i).dense⟩

def build (J : ℕ → Set (Stage θ)) (w : ℕ → Whole L) (p : Whole L) : ℕ → Whole L
  | 0 => p
  | n+1 => paste (J n) (build J w p n) (w n)

theorem coherent (mon : Monotone J) (w : ℕ → Whole L) (p : Whole L) {j k : ℕ} (l : j ≤ k) :
    Agree (J j) (build J w p j) (build J w p k) := by
  induction k,l using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n l h => exact fun i e => (h i e).trans ((paste_agree _ _ _ _ (mon l e)).symm)

theorem fused (mon : Monotone J) (w : ℕ → Whole L) (p : Whole L) :
    ∃ q, Agree (J 0) p q ∧ ∀ r n, Agree (J n) (paste (J 0) r q) (build J w r n) := by
  let f (j : Stage θ) : Letter L j :=
    if h : ∃ n, j ∈ J n then (build J w p h.choose).val j else none
  have e (n) (j) (l : j ∈ J n) : f j = (build J w p n).val j := by
    have h : ∃ n, j ∈ J n := ⟨n,l⟩
    rw [show f j = (build J w p h.choose).val j from dite_eq_left h]
    rcases le_total h.choose n with a|a
    · exact coherent mon w p a _ h.choose_spec
    exact (coherent mon w p a _ l).symm
  have c : (used f).Countable := by
    refine (countable_iUnion fun n => (build J w p n).small).mono ?_
    intro i k
    by_cases h : ∃ n, i ∈ J n
    · obtain ⟨n,l⟩ := h
      exact mem_iUnion.mpr ⟨n,fun z => k ((e n i l).trans z)⟩
    exact (k (dite_eq_right h)).elim
  let q : Whole L := ⟨f,c,subset_univ _⟩
  refine ⟨q,fun i u => (e 0 i u).symm,?_⟩
  intro r n
  induction n with
  | zero => exact paste_agree _ _ _
  | succ n ih =>
    intro i l
    by_cases a : i ∈ J n
    · exact (ih i a).trans (paste_agree (J n) (build J w r n) (w n) _ a).symm
    have b : i ∉ J 0 := fun h => a (mon (Nat.zero_le _) h)
    change (if i ∈ J 0 then r.val i else f i) = _
    rw [ite_eq_right b,e _ _ l,build,build]
    simp only [paste,ite_eq_right a]

theorem generated_bound (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (v : Valid W B) (b : Lower B) (mon : Monotone J)
    (cover : ∀ i ∈ m.times, i ∈ B → ∃ n, i ∈ J n)
    (hit : ∀ n, Le W (J n) q (x n).p) : Bounds W B (generated B x) q := by
  have later {j k : ℕ} (h : j ≤ k) : Le W B (x k).p (x j).p := by
    induction k,h using Nat.le_induction with
    | base => exact Le.self _ _ _
    | succ k _ ih => exact (path k).step.trans ih
  rintro y ⟨_,n,l⟩
  refine Le.trans ?_ l
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro k
    by_cases u : i ∈ used (x n).p.val
    · obtain ⟨j,h⟩ := cover _ (m.closed.support _ ((x n).ok.sub (x n).member) u) k
      exact (W i).le_trans _ _ _ (hit (max n j) i (mon (le_max_right n j) h))
        (later (le_max_left n j) _ k)
    have a : (x n).p.val i = none := not_not.mp u
    change (W i).le (q.view i) ((x n).p.cut i,(x n).p.val i)
    rw [a]
    exact (v i k).empty (Le.cut (W := W) fun j h => ih j h (b i k h))

theorem uniform (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (v : Valid W B) (b : Lower B) (mon : Monotone J)
    (low : ∀ n, Lower (J n)) (cover : ∀ i ∈ m.times, i ∈ B → ∃ n, i ∈ J n) :
    ∃ y, (x 0).stage ≤ y ∧ ∃ q, q ∈ s.knows y ∧ Agree (J 0) (x 0).p q ∧
      ∀ r, Bounds W (J 0) (x 0).G r → s.master (x 0).stage y (J 0) r →
        Bounds W B (generated B x) (paste (J 0) r q) := by
  obtain ⟨z,g⟩ := s.limit (fun n => (x n).stage)
    (monotone_nat_of_le_succ (fun n => (path n).grows))
  choose w t using fun n => (path n).respond z (g (n+1))
  obtain ⟨q,h,e⟩ := fused mon w (x 0).p
  obtain ⟨y,l,u⟩ := s.add z q
  refine ⟨y,(g 0).trans l,q,u,h,?_⟩
  intro r a d
  have each (n) : Bounds W (J n) (x n).G (build J w r n) ∧
      s.master (x n).stage z (J n) (build J w r n) := by
    induction n with
    | zero => exact ⟨a,(s.split _ _ _ (g 0) l _ _ d).1⟩
    | succ n ih => exact t n _ ih.1 ih.2
  exact generated_bound path v b mon cover fun n => ((e r n).le W (low n)).trans
    ((each n).1 _ (x n).member)

theorem limits (v : Valid W B) (b : Lower B) (bd : B ⊆ D) (hb : B ∈ m.spans)
    (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, i ∈ m.times → Reach s (Iio i)) : Reach s B := by
  intro A ha a ab G g p kp y
  by_cases h : B ⊆ A
  · obtain rfl := Subset.antisymm ab h
    exact same a g kp y
  obtain ⟨J,rfl,mon,info,cover⟩ := HighPath.stages m.closed a ha hb h lim
  have top : Dense W B univ := fun p => ⟨p,trivial,Le.self _ _ _⟩
  obtain ⟨Z,e⟩ := (m.closed.families.mono
    (show {E ∈ m.dense | Dense W B E} ⊆ m.dense from fun _ e => e.1)).exists_eq_range
      ⟨univ,m.closed.top,top⟩
  have prop (n) : Lower (J n) ∧ J n ⊆ B ∧ J n ∈ m.spans := by
    cases n with
    | zero => exact ⟨a,ab,ha⟩
    | succ n =>
      obtain ⟨i,t,k,r⟩ := info n
      rw [r]
      exact ⟨lower_io _,b i k,m.closed.known _ t⟩
  have move (n) (x : State s (J n)) : ∃ z : State s (J (n+1)), AdvancesTo B (Z n) x z := by
    have t : Z n ∈ {F ∈ m.dense | Dense W B F} := by rw [e]; exact mem_range_self _
    obtain ⟨i,r,o,l⟩ := info n
    have u : Reach s (J (n+1)) := by rw [l]; exact ih i o r
    exact advance (mon (Nat.le_succ n)) (prop _).2.1 bd (prop n).2.2 hb (prop _).2.2
      (prop n).1 b (prop _).1 v t.1 t.2 u x
  choose f hf using move
  let x : ∀ n, State s (J n) := Nat.rec ⟨G,g,p,kp,y⟩ f
  have path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)) := fun n => hf n (x n)
  obtain ⟨k,l⟩ := generated_ok path (fun F m d => mem_range.mp
    (e ▸ (show F ∈ {U ∈ _ | Dense W B U} from ⟨m,d⟩)))
  obtain ⟨z,h,t⟩ := uniform path v b mon (fun n => (prop n).1) cover
  exact ⟨z,h,generated B x,k,l,t⟩

theorem reach (s : Context m D X) (v : Valid W D) (b : Lower D) (hb : D ∈ m.spans) :
    Reach s D := by
  have prove (A) (u : A ⊆ D) (a : Lower A) (ha : A ∈ m.spans)
      (ih : ∀ i ∈ A, i ∈ m.times → Reach s (Iio i)) : Reach s A := by
    by_cases h : ∀ i ∈ A, ∃ j ∈ A, i < j
    · exact limits (fun i m => v i (u m)) a u ha h ih
    push Not at h
    obtain ⟨i,f,g⟩ := h
    have e : A = Iic i := by
      apply Subset.antisymm (fun j l => g j l)
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a i f k
      exact f
    subst A
    exact successor (m.closed.greatest _ ha) u (ih i f (m.closed.greatest _ ha))
  apply prove D Subset.rfl b hb
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro t k
    exact prove _ (b i t) (lower_io _) (m.closed.known i k) (fun j l => ih j l (b i t l))

theorem total [Nonempty X] (s : Context m D X) (v : Valid W D) (b : Lower D)
    (hb : D ∈ m.spans) (k : p ∈ m.plans) :
    ∃ q, Le W D q p ∧ ∀ E ∈ m.dense, Dense W D E → ∃ y ∈ E, y ∈ m.plans ∧ Le W D q y := by
  have l (r t : Whole L) : Le W ∅ r t := fun _ h => (notMem_empty _ h).elim
  have f : m.Filter ∅ m.plans := by
    refine ⟨Subset.rfl,fun _ _ _ _ => ⟨p,k,l _ _,l _ _⟩,fun _ _ _ h _ => h,?_⟩
    intro E e d
    obtain ⟨y,_,h⟩ := d p
    exact m.closed.reflect _ e ⟨y,h⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y,h,J,t,d,q,_,_,g⟩ := s.reach v b hb _ m.empty
    (fun _ a => (notMem_empty _ a).elim) (empty_subset _) _ f _ k x
  have u := g p (fun _ _ => l _ _) (s.start x y h p)
  refine ⟨_,u _ d,?_⟩
  intro E e a
  obtain ⟨w,j,z⟩ := t.hits _ e fun r => by
    obtain ⟨w,g,c⟩ := a r
    exact ⟨w,c,g⟩
  exact ⟨w,z,t.sub j,u _ j⟩

end Context
end
end PaperII.Towers.Hull
