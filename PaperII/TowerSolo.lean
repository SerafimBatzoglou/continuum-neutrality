import PaperII.TowerSystem

/-! # One-model properness with explicit support

A support refinement of HighPath.extension. Every new coordinate
of the answer can be confined to the countable model. This is needed
when mixing the answers over many possible initial conditions. -/
namespace PaperII.Towers.Solo
open Set Neutral.Long HighPath
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {M : Set (Whole L)} {N : Set (Set (Whole L))}
  {T : Set (Stage θ)} {S : Set (Set (Stage θ))}

def Restricted (A B T : Set (Stage θ)) (p : Whole L) :=
  ∀ i ∈ B, i ∉ A → i ∉ T → p.val i = none

def ExtendIn (W : Run L) (M : Set (Whole L)) (N : Set (Set (Whole L)))
    (T : Set (Stage θ)) (S : Set (Set (Stage θ))) (B : Set (Stage θ)) :=
  ∀ A ∈ S, Lower A → A ⊆ B → ∀ x : Turn W M N A,
    ∃ q, Agree A x.cond q ∧ Master W B M N q ∧ Covers x.tail B q ∧ Restricted A B T q

theorem advance (cl : Closed W M N T S) (v : Valid W B)
    (a : Lower A) (b : Lower B) (c : Lower C)
    (ac : A ⊆ C) (cb : C ⊆ B) (ha : A ∈ S) (hb : B ∈ S)
    {D : Set (Whole L)} (hd : D ∈ N) (d : Dense W B D)
    (ih : ExtendIn W M N T S C) (x : Turn W M N A) :
    ∃ t : Turn W M N C, Move B D x t ∧ Restricted A C T t.cond := by
  obtain ⟨s,h⟩ := answer cl v a b (ac.trans cb) ha hb hd d x
  obtain ⟨q,e,k,g,z⟩ := ih A ha a ac ⟨_,x.master,s⟩
  obtain ⟨t,f⟩ := s.promote (B := C) (fun i l => v i (cb l)) a c ac e g
  refine ⟨⟨q,k,t⟩,⟨e,?_⟩,z⟩
  intro r l
  obtain ⟨u,j,z,m⟩ := s.total r ((l.sub ac).trans (e.symm.le W a))
  have w := paste_le v a b j
  have n := s.down ((paste_agree A u r).le W a) m
  have val := h _ _ n
  exact ⟨_,w,fun _ l => ite_eq_right l.2,z,val.1,(f _ _).mpr ⟨(w.sub cb).trans l,n⟩,val.2⟩


variable {J : ℕ → Set (Stage θ)} {D : ℕ → Set (Whole L)}
    {x : ∀ n, Turn W M N (J n)}

theorem join (v : Valid W B) (reg : Regular W B) (b : Lower B)
    (low : ∀ n, Lower (J n)) (sub : ∀ n, J n ⊆ B)
    (mon : Monotone J) (cover : ∀ y ∈ M, ∀ i ∈ used y.val, i ∈ B → ∃ n, i ∈ J n)
    (all : ∀ E ∈ N, Dense W B E → ∃ n, D n = E)
    (next : ∀ n, ∀ s : Turn W M N (J n), ∃ t : Turn W M N (J (n+1)), Move B (D n) s t ∧
      Restricted (J n) (J (n+1)) T t.cond)
    (s : Turn W M N (J 0)) :
    ∃ q, Agree (J 0) s.cond q ∧ Master W B M N q ∧ Covers s.tail B q ∧ Restricted (J 0) B T q := by
  choose f hf using next
  let X : ∀ n, Turn W M N (J n) := Nat.rec s f
  have ok : ∀ n, Move B (D n) (X n) (X (n+1)) := fun n => (hf n (X n)).1
  obtain ⟨w,h⟩ := fuse mon ok
  let q := paste (⋃ n, J n) w (Plan.blank L univ)
  have eq (n) : Agree (J n) q (X n).cond :=
    fun i e => ((paste_agree _ _ _).sub (subset_iUnion J n) i e).trans (h n i e)
  have c := fused_covers v reg b low sub mon cover ok eq
  refine ⟨q,(eq 0).symm,fused_master low sub all ok eq c,c 0,?_⟩
  intro i _ o r
  by_cases m : i ∈ ⋃ n, J n
  · obtain ⟨n,j⟩ := mem_iUnion.mp m
    induction n with
    | zero => exact (o j).elim
    | succ n ih =>
      by_cases a : i ∈ J n
      · exact ih a
      exact (eq _ _ j).trans ((hf n (X n)).2 _ j a r)
  exact ite_eq_right m

theorem limits (cl : Closed W M N T S) (v : Valid W B) (reg : Regular W B)
    (b : Lower B) (hb : B ∈ S) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, i ∈ T → ExtendIn W M N T S (Iio i)) : ExtendIn W M N T S B := by
  intro A ha a ab x
  by_cases h : B ⊆ A
  · obtain rfl := Subset.antisymm ab h
    exact ⟨_,fun _ _ => rfl,x.master,(fun _ _ _ e => x.tail.below e),fun _ d g => (g d).elim⟩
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
  refine join v reg b (fun n => (prop n).1) (fun n => (prop n).2.1) mon
    (fun y k i j l => cover i (cl.support y k j) l) (D := D) ?_ ?_ x
  · intro E k d
    exact mem_range.mp (e ▸ (show E ∈ {F ∈ N | Dense W B F} from ⟨k,d⟩))
  intro n t
  have k : D n ∈ {F ∈ N | Dense W B F} := by rw [e]; exact mem_range_self _
  obtain ⟨i,r,o,l⟩ := info n
  have u : ExtendIn W M N T S (J (n+1)) := by rw [l]; exact ih i o r
  exact advance cl v (prop n).1 b (prop _).1 (mon (Nat.le_succ n)) (prop _).2.1
    (prop n).2.2 hb k.1 k.2 u t

theorem successor (t₀ : i ∈ T) (v : Valid W (Iic i)) (add : Add W M N i)
    (ih : ExtendIn W M N T S (Iio i)) : ExtendIn W M N T S (Iic i) := by
  intro A ha a l x
  by_cases h : i ∈ A
  · have w : Iic i ⊆ A := by
      intro j m
      rcases lt_or_eq_of_le (show j ≤ i from m) with k|rfl
      · exact a _ h k
      exact h
    obtain rfl := Subset.antisymm l w
    exact ⟨_,fun _ _ => rfl,x.master,(fun _ _ _ e => x.tail.below e),fun _ d g => (g d).elim⟩
  have s := before_missing a h
  obtain ⟨q,e,k,g,z⟩ := ih A ha a s x
  obtain ⟨t,f⟩ := x.tail.promote (B := Iio i) (fun j o => v j (Iio_subset_Iic_self o))
    a (lower_io i) s e g
  obtain ⟨r,d,y,c⟩ := add ⟨q,k,t⟩
  refine ⟨r,fun j m => (e j m).trans (d j (s m)),y,?_,?_⟩
  · intro u z w n
    exact c _ _ w ((f _ _).mpr
      ⟨(w.sub Iio_subset_Iic_self).trans (d.symm.le W (lower_io i)),n⟩)
  intro j m b h
  have low := lt_of_le_of_ne (show j ≤ i from m) (fun e => h (e.symm ▸ t₀))
  exact (d _ low).symm.trans (z _ low b h)
theorem extension (cl : Closed W M N T S) (v : Valid W B) (reg : Regular W B)
    (b : Lower B) (hb : B ∈ S) (step : ∀ i ∈ B, i ∈ T → Add W M N i) :
    ExtendIn W M N T S B := by
  have build (A) (u : A ⊆ B) (a : Lower A) (ha : A ∈ S)
      (ih : ∀ i ∈ A, i ∈ T → ExtendIn W M N T S (Iio i)) : ExtendIn W M N T S A := by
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
    exact successor (cl.greatest _ ha) (fun j l => v j (u l)) (step i (u m) (cl.greatest _ ha))
      (ih i m (cl.greatest _ ha))
  apply build B Subset.rfl b hb
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m k
    exact build _ (b i m) (lower_io _) (cl.known i k) (fun j l => ih j l (b i m l))


end
end PaperII.Towers.Solo
