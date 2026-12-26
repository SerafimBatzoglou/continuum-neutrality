import PaperII.CHSecondClosedMix
import PaperII.CHSecondInterval
/-! # Countable towers for closed mixed factors -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

namespace ClosedStep
open HighPath
open HighPath.Tag (before next after)
open Moore.Iteration.Skolem (Often)
open CHSecond.Stages (Base Lang)

variable (A : HighPath.Block P (Option E)) {p q : P} {x y : P × Option E}
  {a b : Option E} {m : Base P E} {C : Set (Base P E)}

variable {J : Type} [LinearOrder J] [Countable J] {M : J → Base P E} {i j : J} {S : Set J}

def Solves (M : J → Base P E) (p : P) (i : J) (S : Set J) :=
  ∀ x, next x ∈ M i → p ≤ x.1 → ∃ b, Handles A (M '' S) x p b

def Scores (M : J → Base P E) :=
  Towers.Chain (LiftAt (inferInstance : Preorder P) A.order) (remember A) M

def IH (M : J → Base P E) (p : P) (S : Set J) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → Solves A M p i (Ico i j)

omit [Countable J] in
theorem internal (k : Scores A M) (u : IH A M p S)
    (iS : i ∈ S) (jS : j ∈ S) (l : i < j) (a : next x ∈ M i) (b : p ≤ x.1) :
    ∃ y, next y ∈ M j ∧ p ≤ y.1 ∧ Handles A (M '' Ico i j) x p y.2 := by
  have sel := k.prior i j j l.le le_rfl (M i)
    (mem_image_of_mem _ (show i ∈ Ico i j from ⟨le_rfl,l⟩)) (k.count i) x a
  exact ⟨_,sel,b,(represent A _ x).choose_spec _ (u i iS j jS l x a b)⟩

omit [Countable J] in
theorem greatest (k : Scores A M) (g : ∀ j, Towers.generic (inferInstance : Preorder P) (M j) p)
    (u : IH A M p S) (v : Stages.ConvexFrom i S) (d : IsGreatest S j) :
    Solves A M p i S := by
  intro x a b
  have h : ∃ y, next y ∈ M j ∧ p ≤ y.1 ∧ A.order.le (p,y.2) (p,x.2) ∧
      ∀ t ∈ S, t < j → Towers.lifted A.order (M t) (p,y.2) := by
    rcases (d.2 v.1).eq_or_lt with rfl|l
    · exact ⟨x,a,b,A.order.le_refl _,fun t m f => (f.not_ge (v.2 t m).1).elim⟩
    obtain ⟨y,r,w,e,t⟩ := internal A k u v.1 d.1 l a b
    exact ⟨y,r,w,e,fun j' m f =>
      t _ (mem_image_of_mem _ (show j' ∈ Ico i j from ⟨(v.2 _ m).1,f⟩))⟩
  obtain ⟨y,w,e,l,t⟩ := h
  obtain ⟨s,f,r⟩ := k.good j p (g j) y w e
  refine ⟨s,A.order.le_trans _ _ _ (A.restrict f) l,?_⟩
  rintro _ ⟨z,m,rfl⟩
  rcases (d.2 m).eq_or_lt with rfl|lt
  · exact r
  exact HighPath.Generic.below (t z m lt) (A.restrict f)

theorem interval (cl : A.Closed) (k : Scores A M)
    (g : ∀ j, Towers.generic (inferInstance : Preorder P) (M j) p)
    (u : IH A M p S) (v : Stages.ConvexFrom i S) : Solves A M p i S := by
  by_cases d : ∃ j, IsGreatest S j
  · obtain ⟨j,m⟩ := d
    exact greatest A k g u v m
  obtain ⟨f,z,inc,e,h⟩ := Stages.cofinal v.1 d
  intro x a b
  let Y (n : ℕ) := {y : P × Option E // next y ∈ M (f n) ∧ p ≤ y.1}
  have step (n : ℕ) (y : Y n) : ∃ z : Y (n+1),
      Handles A (M '' Ico (f n) (f (n+1))) y.val p z.val.2 := by
    obtain ⟨z,m,d,t⟩ := internal A k u (e n) (e (n+1)) (inc (Nat.lt_succ_self _))
      y.property.1 y.property.2
    exact ⟨⟨z,m,d⟩,t⟩
  choose w hw using step
  let y (n : ℕ) := Nat.rec (motive := Y) ⟨x,by rw [z];exact a,b⟩ w n
  obtain ⟨s,l⟩ := cl p (fun n => (y n).val.2) (fun n => (hw n (y n)).1)
  refine ⟨s,l 0,?_⟩
  rintro _ ⟨j,m,rfl⟩
  have pos : ∃ n, j < f (n+1) := by
    obtain ⟨n,l⟩ := h _ m
    exact ⟨n,l.trans (inc (Nat.lt_succ_self _))⟩
  let n := Nat.find pos
  have prior : f n ≤ j := by
    cases eq : n with
    | zero => exact z ▸ (v.2 _ m).1
    | succ i =>
      exact le_of_not_gt (Nat.find_min pos (show i < n by rw [eq];exact Nat.lt_succ_self _))
  have a : j ∈ Ico (f n) (f (n+1)) := ⟨prior,Nat.find_spec pos⟩
  exact HighPath.Generic.below ((hw n (y n)).2 _ (mem_image_of_mem _ a)) (l (n+1))

theorem intervals [WellFoundedLT J] (cl : A.Closed) (k : Scores A M)
    (g : ∀ j, Towers.generic (inferInstance : Preorder P) (M j) p) (j : J) :
    ∀ i < j, Solves A M p i (Ico i j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i l
    refine interval A cl k g ?_ ⟨⟨le_rfl,l⟩,fun k m =>
      ⟨m.1,fun _ a b => ⟨a,b.trans_lt m.2⟩⟩⟩
    exact fun _ _ _ h d => ih _ h.2 _ d

theorem tower_step (cl : A.Closed) :
    Towers.TowerStep (inferInstance : Preorder P) A.order := by
  refine ⟨LiftAt _ A.order,remember A,HighPath.lift_iff.mpr cl.good,suitable A,?_⟩
  intro J _ _ _ _ M k x z p l g
  have b : Solves A M p ⊥ univ := interval A cl k g
    (fun _ _ j _ => intervals A cl k g j _) ⟨mem_univ _,fun _ _ => ⟨bot_le,fun _ _ _ => mem_univ _⟩⟩
  obtain ⟨a,e,u⟩ := b x z l
  exact ⟨p,le_rfl,a,A.order.le_trans _ _ _ e (A.same l _),
    fun j => u _ (mem_image_of_mem _ (mem_univ j))⟩

end ClosedStep

end
end PaperII.Small
