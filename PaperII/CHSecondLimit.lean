import PaperII.CHSecondInterval

/-! # The no-last-model case of tower properness -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

open Moore.Iteration.Skolem (Often Rule Outputs)
namespace Stages
open HighPath.Tag (past before next after)

variable {c : Mix.Coding T.system E} {M : ModelOf c} {m n : Base P E}

variable {J : Type} [LinearOrder J] [Countable J] {N : J → ModelOf c} {i j k : J}
  {S : Set J} {x : Node T} {F : Set I} {w : Writer}

variable {D : Set I} {v : Writer}

theorem union (b : ℕ → Part) (anti : Antitone b)
    (l : ∀ n, (b n).top < δ) (g : ∀ i < δ, ∃ n, i < (b n).top)
    (e : ∀ n, Honors D v (b n)) :
    ∃ t : Part, t.top = δ ∧ (∀ n, t ≤ b n) ∧ Honors D v t := by
  let f : Writer := fun i => if h : i < δ then (b (g i h).choose).words i else v i
  have bound (n : ℕ) : part δ f ≤ b n := by
    refine ⟨(l n).le,?_⟩
    intro i h
    have k := h.trans (l n)
    rw [read_part _ _ k]
    simp only [f,dite_eq_left k]
    exact ((anti (le_max_left (g i k).choose n)).2 i (g i k).choose_spec).symm.trans
      ((anti (le_max_right _ _)).2 i h)
  refine ⟨part δ f,rfl,bound,?_⟩
  intro i m h
  obtain ⟨n,k⟩ := g i h
  exact ((bound n).2 i k).trans (e n _ m k)

theorem blocks (sys : System N p) (h : Induction N p S)
    (a : Lives (N i) p x) (b : ℕ → J) (z : b 0 = i) (inc : StrictMono b)
    (e : ∀ n, b n ∈ S) (sp : Sparse (cap (N '' S)) D) (o : Honors D v x.data) :
    ∃ y : ℕ → Node T, y 0 = x ∧
      ∀ n, Work (N '' Ico (b n) (b (n+1))) (y n) D v p (y (n+1)).data := by
  let Y (n : ℕ) := {y : Node T // Lives (N (b n)) p y ∧ Honors D v y.data}
  have step (n : ℕ) (y : Y n) : ∃ u : Y (n+1),
      Work (N '' Ico (b n) (b (n+1))) y.val D v p u.val.data := by
    have t := (sys.rich (b n) (b (n+1)) (inc.monotone (Nat.le_succ n))).1
    have l := t.trans_le (le_cap ((Set.to_countable _).image _) (mem_image_of_mem N (e (n+1))))
    have f := (sp.2 _ l).subset (inter_subset_inter_right _ (Iio_subset_Iic_self))
    obtain ⟨u,m,g⟩ := extend_at sys h (e n) (e (n+1)) (inc (Nat.lt_succ_self n))
      y.property.1 f y.property.2
    exact ⟨⟨_,m,g.honors⟩,g⟩
  choose u hu using step
  let y (n : ℕ) := Nat.rec (motive := Y) ⟨x,by rw [z];exact a,o⟩ u n
  exact ⟨fun n => (y n).val,rfl,fun n => hu n (y n)⟩

theorem limit (sys : System N p) (h : Induction N p S) (k : ConvexFrom i S)
    (no : ¬ ∃ j, IsGreatest S j) : Solves N p i S := by
  obtain ⟨b,z,inc,e,d⟩ := cofinal k.1 no
  have sm := (Set.to_countable S).image N
  have bound n := le_cap sm (mem_image_of_mem N (e n))
  have climb (n) : (N (b n)).height < cap (N '' S) :=
    (sys.strict (inc (Nat.lt_succ_self n))).trans_le (bound (n+1))
  intro x a F fin w u
  have l := ((N i).inside.low _ ((N i).knows a.2).2).trans (show (N i).height < _ from z ▸ climb 0)
  obtain ⟨D,v,sp,o,r⟩ := fill (sys.full ⟨i,k.1⟩) l fin u
  obtain ⟨y,yz,work⟩ := blocks sys h a b z inc e sp o
  let f := fun n => (y n).data
  have anti : Antitone f := antitone_nat_of_succ_le fun n => (work n).extends'
  have low (n) : (f n).top < cap (N '' S) := by
    cases n with
    | zero => simpa only [f,yz] using l
    | succ n =>
      exact (work n).length.trans_lt
        ((sys.rich _ _ (inc.monotone (Nat.le_succ n))).1.trans_le (bound _))
  have honors (n) : Honors D v (f n) := by
    cases n with
    | zero => simpa only [f,yz] using o
    | succ n => exact (work n).honors
  have high (j) (b' : j < cap (N '' S)) : ∃ n, j < (f n).top := by
    obtain ⟨_,⟨m,t,rfl⟩,g⟩ := cap_above sm b'
    obtain ⟨n,w⟩ := d m t
    have i : b n ∈ Ico (b n) (b (n+1)) := ⟨le_rfl,inc (Nat.lt_succ_self _)⟩
    exact ⟨n+1,((g.trans (sys.strict w)).trans_le
      (le_cap ((Set.to_countable _).image _) (mem_image_of_mem N i))).trans_eq (work n).length.symm⟩
  obtain ⟨t,ht,lt,m⟩ := union f anti low high honors
  obtain ⟨b',tst⟩ := r t ht m
  have valid : (T.valid t).atCond p := by
    apply (T.valid_at ..).mpr
    intro j l lim
    rcases (l.trans_eq ht).eq_or_lt with rfl|ll
    · exact tst
    obtain ⟨n,g⟩ := high j ll
    have v := g.trans_le (anti (Nat.le_succ _)).1
    exact T.stable _ lim _ _ ∅ finite_empty (fun i k _ => (lt (n+1)).2 i (k.trans v)) p
      ((T.valid_at ..).mp (work n).valid _ v.le lim)
  have start := lt 0
  change t ≤ (y 0).data at start
  rw [yz] at start
  refine ⟨t,a.1,valid,start,ht,b',?_⟩
  rintro _ ⟨j,m,rfl⟩
  have pos : ∃ n, j < b (n+1) := by
    obtain ⟨n,l⟩ := d _ m
    exact ⟨n,l.trans (inc (Nat.lt_succ_self _))⟩
  let n := Nat.find pos
  have prior : b n ≤ j := by
    cases w : n with
    | zero => exact z ▸ (k.2 _ m).1
    | succ i =>
      exact le_of_not_gt (Nat.find_min pos (show i < n by rw [w];exact Nat.lt_succ_self _))
  have a : j ∈ Ico (b n) (b (n+1)) := ⟨prior,Nat.find_spec pos⟩
  exact ((work n).all _ (mem_image_of_mem _ a)).below le_rfl (lt (n+1)) valid

theorem interval (tot : Total P) (sys : System N p) (h : Induction N p S)
    (a : ConvexFrom i S) : Solves N p i S := by
  by_cases b : ∃ j, IsGreatest S j
  · obtain ⟨j,k⟩ := b
    exact finish tot sys h a k
  exact limit sys h a b

variable [WellFoundedLT J]

theorem intervals (tot : Total P) (sys : System N p) (j : J) :
    ∀ i < j, Solves N p i (Ico i j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i l
    refine interval tot sys ?_ ⟨⟨le_rfl,l⟩,fun k m =>
      ⟨m.1,fun _ a b => ⟨a,b.trans_lt m.2⟩⟩⟩
    exact fun _ _ _ h d => ih _ h.2 _ d

theorem solve [OrderBot J] (tot : Total P) (sys : System N p)
    (a : Lives (N ⊥) p x) :
    ∃ t, (T.valid t).atCond p ∧ t ≤ x.data ∧ ∀ j, All (N j) p t := by
  have u : Solves N p ⊥ univ := interval tot sys
    (fun _ _ j _ => intervals tot sys j _) ⟨mem_univ _,fun _ _ => ⟨bot_le,fun _ _ _ => mem_univ _⟩⟩
  obtain ⟨t,k⟩ := u x a ∅ finite_empty zeroPart.words (fun _ h => (notMem_empty _ h).elim)
  exact ⟨t,k.valid,k.extends',fun j => k.all _ (mem_image_of_mem _ (mem_univ j))⟩

end Stages

end
end PaperII.CHSecond
