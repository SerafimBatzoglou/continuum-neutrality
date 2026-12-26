import PaperII.CHSecondSingle

/-! # Interval induction on the models of a countable well-order -/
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

structure System (N : J → ModelOf c) (p : P) : Prop where
  ready : ∀ j, ReadyAt (N j) p
  rich : ∀ i j, i ≤ j → Rich (N '' Ico i j) (N j)
  can : ∀ δ ≤ cap (range N), AtLimit δ → Can T δ p

def ConvexFrom (i : J) (S : Set J) :=
  i ∈ S ∧ ∀ j ∈ S, i ≤ j ∧ ∀ k, i ≤ k → k ≤ j → k ∈ S

def Solves (N : J → ModelOf c) (p : P) (i : J) (S : Set J) :=
  ∀ x, Lives (N i) p x → ∀ F, F.Finite → ∀ w, Honors F w x.data →
    ∃ t, Work (N '' S) x F w p t

def Induction (N : J → ModelOf c) (p : P) (S : Set J) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → Solves N p i (Ico i j)

omit [Countable J] in
theorem extend_at (sys : System N p) (h : Induction N p S) (b : i ∈ S) (d : j ∈ S)
    (l : i < j) (m : Lives (N i) p x) (f : (F ∩ Iio (cap (N '' Ico i j))).Finite)
    (o : Honors F w x.data) :
    ∃ y, Lives (N j) p y ∧ Work (N '' Ico i j) x F w p y.data := by
  obtain ⟨t,g⟩ := h _ b _ d l x m _ f w (fun i k => o i k.1)
  have u : x ∈ partsOf (N '' Ico i j) := mem_biUnion
    (mem_image_of_mem _ (show i ∈ Ico i j from ⟨le_rfl,l⟩)) m.2
  apply internal (sys.rich i j l.le) (sys.ready j) u f (t := t)
  exact {g with honors := fun i k d => g.honors i ⟨k,d.trans_eq g.length⟩ d}

theorem System.strict (sys : System N p) : StrictMono fun j => (N j).height := by
  intro i j l
  exact (le_cap ((Set.to_countable _).image N)
    (mem_image_of_mem _ (show i ∈ Ico i j from ⟨le_rfl,l⟩))).trans_lt (sys.rich i j l.le).1

theorem System.full (sys : System N p) (k : S.Nonempty) :
    Can T (cap (N '' S)) p := by
  have sm := (Set.to_countable S).image N
  apply sys.can _ _ (cap_limit sm (k.image _))
  exact cap_le sm (fun _ h => le_cap (countable_range N) (image_subset_range _ _ h))

theorem finish (tot : Total P) (sys : System N p) (h : Induction N p S) (v : ConvexFrom i S)
    (m : IsGreatest S j) : Solves N p i S := by
  have eq : cap (N '' S) = (N j).height := by
    have small := (Set.to_countable S).image N
    apply le_antisymm _ (le_cap small (mem_image_of_mem _ m.1))
    apply cap_le small
    rintro _ ⟨k,l,rfl⟩
    exact sys.strict.monotone (m.2 l)
  have can : Can T (N j).height p := eq ▸ sys.full ⟨j,m.1⟩
  intro x a F fin w o
  have prior : ∃ y, Lives (N j) p y ∧ y.data ≤ x.data ∧ Honors F w y.data ∧
      ∀ k ∈ S, k < j → All (N k) p y.data := by
    rcases (m.2 v.1).eq_or_lt with rfl|lt
    · exact ⟨x,a,le_rfl,o,fun k l d => (d.not_ge (v.2 k l).1).elim⟩
    obtain ⟨y,b,d⟩ := extend_at sys h v.1 m.1 lt a (fin.subset inter_subset_left) o
    exact ⟨y,b,d.extends',d.honors,fun k e f =>
      d.all _ (mem_image_of_mem _ (show k ∈ Ico i j from ⟨(v.2 _ e).1,f⟩))⟩
  obtain ⟨y,b,d,e,k⟩ := prior
  obtain ⟨t,r,l,g,u,z⟩ := single tot (sys.ready _) can b fin e
  refine ⟨t,a.1,r,l.trans d,g.trans eq.symm,u,?_⟩
  rintro _ ⟨n,w,rfl⟩
  rcases (m.2 w).eq_or_lt with rfl|f
  · exact z
  exact (k n w f).below le_rfl l r

theorem cofinal (h : i ∈ S) (no : ¬ ∃ j, IsGreatest S j) :
    ∃ f : ℕ → J, f 0 = i ∧ StrictMono f ∧ (∀ n, f n ∈ S) ∧ ∀ j ∈ S, ∃ n, j < f n := by
  obtain ⟨u,hu⟩ := (Set.to_countable S).exists_eq_range ⟨i,h⟩
  have g (x : S) : ∃ y : S, x < y := by
    by_contra! b
    exact no ⟨x,x.property,fun j k => b ⟨j,k⟩⟩
  choose b d using g
  let z (n : ℕ) : S := ⟨u n,hu.symm ▸ mem_range_self _⟩
  let f (n : ℕ) := Nat.rec (motive := fun _ => S) ⟨i,h⟩ (fun n x => b (max (z n) x)) n
  have e n : max (z n) (f n) < f (n+1) := d _
  refine ⟨fun n => (f n).val,rfl,strictMono_nat_of_lt_succ
    (fun n => Subtype.coe_lt_coe.mpr ((le_max_right _ _).trans_lt (e n))),fun n => (f n).property,?_⟩
  intro j k
  obtain ⟨n,rfl⟩ := mem_range.mp (hu ▸ k)
  exact ⟨n+1,Subtype.coe_lt_coe.mpr ((le_max_left _ _).trans_lt (e n))⟩

end Stages

end
end PaperII.CHSecond
