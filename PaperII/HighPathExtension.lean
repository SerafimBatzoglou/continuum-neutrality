import PaperII.HighPathFusion

/-!
# The extension lemma

A projected dense family tests incompatibility with the old choice or
asks for a full extension of that choice. Thus a master condition in a
short order already finds, locally, a suitable later condition in the
hull. No closure of the hull under countable sequences is required.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
variable {M : Set (Whole L)} {N : Set (Set (Whole L))}

variable {T : Set (Stage θ)} {S : Set (Set (Stage θ))}

def project (W : Run L) (A B : Set (Stage θ)) (y : Whole L)
    (D : Set (Whole L)) : Set (Whole L) :=
  {t | (¬ ∃ u, Le W A u t ∧ Le W A u y) ∨ (Le W B t y ∧ t ∈ D)}

theorem project_dense (v : Valid W B) (a : Lower A) (b : Lower B) (ab : A ⊆ B)
    {D : Set (Whole L)} (d : Dense W B D) (y : Whole L) :
    Dense W A (project W A B y D) := by
  intro p
  by_cases h : ∃ u, Le W A u p ∧ Le W A u y
  · obtain ⟨u,l,g⟩ := h
    obtain ⟨z,k,e⟩ := d (paste A u y)
    exact ⟨z,.inr ⟨e.trans (paste_le v a b g),k⟩,
      (e.sub ab).trans (((paste_agree _ _ _).le W a).trans l)⟩
  exact ⟨p,.inl h,Le.self _ _ _⟩

structure Closed (W : Run L) (M : Set (Whole L)) (N : Set (Set (Whole L)))
    (T : Set (Stage θ)) (S : Set (Set (Stage θ))) : Prop where
  families : N.Countable
  top : univ ∈ N
  points : T.Countable
  support : ∀ y ∈ M, used y.val ⊆ T
  known : ∀ i ∈ T, Iio i ∈ S
  greatest : ∀ i, Iic i ∈ S → i ∈ T
  sample : ∀ A ∈ S, ∀ B ∈ S, ¬ B ⊆ A → ∃ i ∈ T, i ∈ B ∧ i ∉ A
  above : ∀ i ∈ T, ∀ B ∈ S, (∃ j ∈ B, i < j) → ∃ j ∈ T, j ∈ B ∧ i < j
  reflect : ∀ D ∈ N, D.Nonempty → ∃ d ∈ M, d ∈ D
  push : ∀ A ∈ S, ∀ B ∈ S, ∀ y ∈ M, ∀ D ∈ N, project W A B y D ∈ N

def Extend (W : Run L) (M : Set (Whole L)) (N : Set (Set (Whole L)))
    (S : Set (Set (Stage θ))) (B : Set (Stage θ)) :=
  ∀ A ∈ S, Lower A → A ⊆ B → ∀ x : Turn W M N A,
    ∃ q, Agree A x.cond q ∧ Master W B M N q ∧ Covers x.tail B q

def Add (W : Run L) (M : Set (Whole L)) (N : Set (Set (Whole L))) (i : Stage θ) :=
  ∀ x : Turn W M N (Iio i),
    ∃ q, Agree (Iio i) x.cond q ∧ Master W (Iic i) M N q ∧ Covers x.tail (Iic i) q

theorem Tail.promote (s : Tail W A M p) (v : Valid W B)
    (a : Lower A) (b : Lower B) (ab : A ⊆ B) (e : Agree A p q)
    (c : Covers s B q) : ∃ t : Tail W B M q,
      ∀ u y, t.picks u y ↔ Le W B u q ∧ s.picks u y := by
  let R (u y) := Le W B u q ∧ s.picks u y
  refine ⟨⟨R,?_,?_,fun h => s.known h.2,fun h => c _ _ h.1 h.2,?_⟩,fun _ _ => Iff.rfl⟩
  · exact fun l h => ⟨l.trans h.1,s.down (l.sub ab) h.2⟩
  · exact fun h k => s.single h.2 k.2
  intro t l
  obtain ⟨u,k,y,h⟩ := s.total t ((l.sub ab).trans (e.symm.le W a))
  have w := paste_le v a b k
  exact ⟨_,w,y,w.trans l,s.down ((paste_agree _ _ _).le W a) h⟩

theorem answer (cl : Closed W M N T S) (v : Valid W B)
    (a : Lower A) (b : Lower B) (ab : A ⊆ B) (ha : A ∈ S) (hb : B ∈ S)
    {D : Set (Whole L)} (hd : D ∈ N) (d : Dense W B D) (x : Turn W M N A) :
    ∃ s : Tail W A M x.cond, ∀ u z, s.picks u z →
      z ∈ D ∧ ∃ y, x.tail.picks u y ∧ Le W B z y := by
  let R (u z) := z ∈ M ∧ Le W A u z ∧ z ∈ D ∧ ∃ y, x.tail.picks u y ∧ Le W B z y
  have down : ∀ {t u z}, Le W A t u → R u z → R t z := by
    rintro t u z l ⟨m,k,o,y,h,g⟩
    exact ⟨m,l.trans k,o,y,x.tail.down l h,g⟩
  have total (t) (l : Le W A t x.cond) : ∃ u, Le W A u t ∧ ∃ z, R u z := by
    obtain ⟨u,k,y,h⟩ := x.tail.total t l
    obtain ⟨z,m,w,r,j,e⟩ := x.master _
      (cl.push A ha B hb y (x.tail.known h) D hd) (project_dense v a b ab d y) u (k.trans l)
    obtain ⟨g,o⟩ := w.resolve_left (fun bad => bad ⟨r,e,j.trans (x.tail.below h)⟩)
    exact ⟨r,j.trans k,z,m,e,o,y,x.tail.down j h,g⟩
  obtain ⟨s,ok⟩ := thin (R := R) (M := M) (p := x.cond) (fun l h => down l h)
    (fun h => h.1) (fun h => h.2.1) total
  exact ⟨s,fun u z h => (ok u z h).2.2⟩

theorem move (cl : Closed W M N T S) (v : Valid W B)
    (a : Lower A) (b : Lower B) (c : Lower C)
    (ac : A ⊆ C) (cb : C ⊆ B) (ha : A ∈ S) (hb : B ∈ S)
    {D : Set (Whole L)} (hd : D ∈ N) (d : Dense W B D)
    (ih : Extend W M N S C) (x : Turn W M N A) :
    ∃ t : Turn W M N C, Move B D x t := by
  obtain ⟨s,h⟩ := answer cl v a b (ac.trans cb) ha hb hd d x
  obtain ⟨q,e,k,g⟩ := ih A ha a ac ⟨_,x.master,s⟩
  obtain ⟨t,f⟩ := s.promote (B := C) (fun i l => v i (cb l)) a c ac e g
  refine ⟨⟨q,k,t⟩,e,?_⟩
  intro r l
  obtain ⟨u,j,z,m⟩ := s.total r ((l.sub ac).trans (e.symm.le W a))
  have w := paste_le v a b j
  have n := s.down ((paste_agree A u r).le W a) m
  have val := h _ _ n
  exact ⟨_,w,fun _ l => ite_eq_right l.2,z,val.1,(f _ _).mpr ⟨(w.sub cb).trans l,n⟩,val.2⟩

theorem before_missing (a : Lower A) (h : i ∉ A) : A ⊆ Iio i := by
  intro j k
  change j < i
  apply lt_of_not_ge
  intro l
  rcases lt_or_eq_of_le l with e|rfl
  · exact h (a _ k e)
  exact h k

theorem stages (cl : Closed W M N T S) (a : Lower A) (ha : A ∈ S)
    (hb : B ∈ S) (h : ¬ B ⊆ A) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j) :
    ∃ J : ℕ → Set (Stage θ), J 0 = A ∧ Monotone J ∧
      (∀ n, ∃ i ∈ T, i ∈ B ∧ J (n+1) = Iio i) ∧
      ∀ i ∈ T, i ∈ B → ∃ n, i ∈ J n := by
  obtain ⟨k,u,f,g⟩ := cl.sample A ha B hb h
  obtain ⟨z,hz⟩ := (cl.points.mono (inter_subset_left (t := B))).exists_eq_range ⟨k,u,f⟩
  have next (n : ℕ) : ∃ j ∈ T ∩ B, z n < j := by
    have h : z n ∈ T ∩ B := by rw [hz]; exact mem_range_self _
    obtain ⟨j,jt,jb,r⟩ := cl.above _ h.1 _ hb (lim _ h.2)
    exact ⟨j,⟨jt,jb⟩,r⟩
  choose w hw dw using next
  let b : ℕ → Stage θ := Nat.rec k fun n r => max r (w n)
  have mb : Monotone b := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have mem (n) : b n ∈ T ∩ B := by
    induction n with
    | zero => exact ⟨u,f⟩
    | succ n ih =>
      change max (b n) (w n) ∈ T ∩ B
      rcases max_choice (b n) (w n) with e|e
      · rwa [e]
      rw [e]; exact hw n
  let J : ℕ → Set (Stage θ) := fun m => Nat.casesOn m A fun n => Iio (b n)
  refine ⟨J,rfl,monotone_nat_of_le_succ ?_,fun n => ⟨_,(mem n).1,(mem n).2,rfl⟩,?_⟩
  · rintro (_|n)
    · exact before_missing a g
    exact Iio_subset_Iio (mb (Nat.le_succ n))
  intro i t d
  obtain ⟨n,rfl⟩ := mem_range.mp (show i ∈ range z by rw [← hz]; exact ⟨t,d⟩)
  exact ⟨n+2,(dw n).trans_le (le_max_right _ _)⟩

theorem limits (cl : Closed W M N T S) (v : Valid W B) (reg : Regular W B)
    (b : Lower B) (hb : B ∈ S) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, i ∈ T → Extend W M N S (Iio i)) : Extend W M N S B := by
  intro A ha a ab x
  by_cases h : B ⊆ A
  · obtain rfl := Subset.antisymm ab h
    exact ⟨_,fun _ _ => rfl,x.master,fun _ _ _ e => x.tail.below e⟩
  obtain ⟨J,rfl,mon,info,cover⟩ := stages cl a ha hb h lim
  have top : Dense W B univ := fun p => ⟨p,trivial,Le.self _ _ _⟩
  obtain ⟨D,e⟩ := (cl.families.mono
    (show {E ∈ N | Dense W B E} ⊆ N from fun _ e => e.1)).exists_eq_range ⟨univ,cl.top,top⟩
  have prop (n) : Lower (J n) ∧ J n ⊆ B ∧ J n ∈ S := by
    cases n with
    | zero => exact ⟨a,ab,ha⟩
    | succ n =>
      obtain ⟨i,t,k,r⟩ := info n
      rw [r]
      exact ⟨lower_io _,b i k,cl.known _ t⟩
  refine fusion v reg b (fun n => (prop n).1) (fun n => (prop n).2.1) mon
    (fun y k i j l => cover i (cl.support y k j) l) (D := D) ?_ ?_ x
  · intro E k d
    exact mem_range.mp (e ▸ (show E ∈ {F ∈ N | Dense W B F} from ⟨k,d⟩))
  intro n t
  have k : D n ∈ {F ∈ N | Dense W B F} := by rw [e]; exact mem_range_self _
  obtain ⟨i,r,o,l⟩ := info n
  have u : Extend W M N S (J (n+1)) := by rw [l]; exact ih i o r
  exact move cl v (prop n).1 b (prop _).1 (mon (Nat.le_succ n)) (prop _).2.1
    (prop n).2.2 hb k.1 k.2 u t

theorem successor (v : Valid W (Iic i)) (add : Add W M N i)
    (ih : Extend W M N S (Iio i)) : Extend W M N S (Iic i) := by
  intro A ha a l x
  by_cases h : i ∈ A
  · have w : Iic i ⊆ A := by
      intro j m
      rcases lt_or_eq_of_le (show j ≤ i from m) with k|rfl
      · exact a _ h k
      exact h
    obtain rfl := Subset.antisymm l w
    exact ⟨_,fun _ _ => rfl,x.master,fun _ _ _ e => x.tail.below e⟩
  have s := before_missing a h
  obtain ⟨q,e,k,g⟩ := ih A ha a s x
  obtain ⟨t,f⟩ := x.tail.promote (B := Iio i) (fun j o => v j (Iio_subset_Iic_self o))
    a (lower_io i) s e g
  obtain ⟨r,d,y,c⟩ := add ⟨q,k,t⟩
  refine ⟨r,fun j m => (e j m).trans (d j (s m)),y,?_⟩
  intro u z w n
  exact c _ _ w ((f _ _).mpr
    ⟨(w.sub Iio_subset_Iic_self).trans (d.symm.le W (lower_io i)),n⟩)

theorem extension (cl : Closed W M N T S) (v : Valid W B) (reg : Regular W B)
    (b : Lower B) (hb : B ∈ S) (step : ∀ i ∈ B, i ∈ T → Add W M N i) :
    Extend W M N S B := by
  have build (A) (u : A ⊆ B) (a : Lower A) (ha : A ∈ S)
      (ih : ∀ i ∈ A, i ∈ T → Extend W M N S (Iio i)) : Extend W M N S A := by
    by_cases h : ∀ i ∈ A, ∃ j ∈ A, i < j
    · exact limits cl (fun i m => v i (u m)) (fun i m => reg i (u m)) a ha h ih
    push Not at h
    obtain ⟨i,m,g⟩ := h
    have e : A = Iic i := by
      apply Subset.antisymm (fun j l => g j l)
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a i m k
      exact m
    subst A
    exact successor (fun j l => v j (u l)) (step i (u m) (cl.greatest _ ha))
      (ih i m (cl.greatest _ ha))
  apply build B Subset.rfl b hb
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m k
    exact build _ (b i m) (lower_io _) (cl.known i k) (fun j l => ih j l (b i m l))

theorem master (cl : Closed W M N T S) (v : Valid W B) (reg : Regular W B)
    (b : Lower B) (hb : B ∈ S) (zero : ∅ ∈ S)
    (step : ∀ i ∈ B, i ∈ T → Add W M N i) (kp : p ∈ M) :
    ∃ q, Le W B q p ∧ Master W B M N q := by
  have base : Master W ∅ M N p := by
    intro D k d r _
    obtain ⟨y,h,_⟩ := d p
    obtain ⟨z,m,g⟩ := cl.reflect _ k ⟨y,h⟩
    exact ⟨z,m,g,r,Le.self _ _ _,fun _ l => (notMem_empty _ l).elim⟩
  let s : Tail W ∅ M p := {
    picks := fun _ y => y = p
    down := fun _ h => h
    single := fun h e => h.trans e.symm
    known := fun h => h.symm ▸ kp
    below := fun _ _ l => (notMem_empty _ l).elim
    total := fun t _ => ⟨t,Le.self _ _ _,p,rfl⟩ }
  obtain ⟨q,_,k,c⟩ := extension cl v reg b hb step ∅ zero (fun _ l => (notMem_empty _ l).elim)
    (empty_subset _) ⟨p,base,s⟩
  exact ⟨q,c q p (Le.self _ _ _) rfl,k⟩

end
end PaperII.HighPath
