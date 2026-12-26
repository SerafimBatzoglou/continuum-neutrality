import Neutral.CHRaw
import Neutral.TowerLift
import Neutral.ShortLists
/-! Inputs to the mixed iteration. The two stage predicates stand for
the named small (<ω₁)-proper iterand and ALM Definition 3.2 at ω.
No rule assumes a mixed iteration, a global enumeration or a final
forcing of B or U. The transfer of the list theorem to the intermediate
extension is an explicit external application of the forcing theorem. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
open ListStep ListStep.Closure

structure ListFacts : Prop where
  size : (𝔠 : Cardinal.{0}) = ℵ₁ → ∀ {C} (g : GoodLadder C) (X : Stream), #(Short g X) ≤ ℵ₁
  master : ∀ {C} {g : GoodLadder C} {X : Stream} (H : I → Hull g X) (α : I),
    Suitable H α → ∀ p : Condition g X, Closure.cond p ∈ (H (Check.index 0)).mem →
      ∃ q ≤ p, ∀ i ≤ α, ∀ E, Closure.ds E ∈ (H i).mem → dense E →
        ∃ r ∈ E, Closure.cond r ∈ (H i).mem ∧ q ≤ r

theorem facts : ListFacts where
  size ch _ := ch_size ch
  master _ α h p m := h.master p m (minIndex α)

abbrev StageTest := ∀ i : Stage, Preorder (Past i) → Preorder (Next i) → Prop
abbrev PriorTest := ∀ i : Stage, Preorder (Past i) → Prop

structure Tests where
  tall : PriorTest
  smallProper : StageTest
  complete : StageTest

def beginAt (i : Stage) : Past i := Plan.blank _
def addNone {i : Stage} (p : Past i) : Next i := (p,none)

structure Eligible (T : Tests) (i : Stage) (O : Preorder (Past i)) : Prop where
  top : ∀ p, O.le p (beginAt i)
  tall : T.tall i O
  total : @TotalProper (Past i) O
  chain : @ChainCondition two (Past i) O

structure Allowed (T : Tests) (i : Stage) (O : Preorder (Past i)) (F : Preorder (Next i)) :
    Prop where
  law : Law O F
  small : T.smallProper i O F
  complete : T.complete i O F

def Handles (b : Logic.Claim) (i : Stage) (F : Preorder (Next i))
    (u : Option b.U → Name (Past i)) :=
  @Answer _ F b (addNone (beginAt i)) (SmallName.map addNone ∘ u)

def Safe (T : Tests) (W : Run) (A : Set Stage) :=
  ∀ i ∈ A, Allowed T i (W.before i) (W i)

structure Rules (b : Logic.Claim) (T : Tests) : Prop where
  /-- Standard CS preservation of (<ω₁)-properness. -/
  tall : ∀ W i, Safe T W (Iio i) → T.tall i (W.before i)
  /-- ALM Theorem 3.3 and the small-step CS chain condition under CH. -/
  preserve : ∀ W A, IsLowerSet A → Safe T W A →
    @TotalProper (Plan A) (W.order A) ∧ @ChainCondition two (Plan A) (W.order A)
  /-- ALM §3 single B step with its bounded name interpretation. -/
  bStep : ∀ i (O : Preorder (Past i)), Eligible T i O →
    ∀ u : Option b.U → Name (Past i), ∃ F, Allowed T i O F ∧ Handles b i F u
  /-- Forcing-theorem transfer of the list facts and of the closure
  conditions on the coded two-step presentation. -/
  listStep : ListFacts → ∀ i (O : Preorder (Past i)), Eligible T i O →
    ∀ N : @Input (Past i) O, #(@Global _ O N) ≤ two →
      @Global.CodedComplete _ O N →
      T.smallProper i O (@Global.order _ O N) ∧ T.complete i O (@Global.order _ O N)

variable {b : Logic.Claim} {T : Tests} {i : Stage}

theorem eligible (r : Rules b T) (W : Run) (u : Safe T W (Iio i)) :
    Eligible T i (W.before i) := by
  obtain ⟨t,c⟩ := r.preserve W (Iio i) (IsLowerSet.Iio _) u
  refine ⟨?_,r.tall W i u,t,c⟩
  intro p j s
  have d : (W.before j).le (p.cut j) ((beginAt i).cut j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro k h
      have a := lt_trans (show k < j from h) s
      rw [Plan.earlier _ h,Plan.earlier _ h]
      exact (u k a).law.empty (ih k h a)
  exact (u j s).law.empty d

def Delivers (b : Logic.Claim) (i : Stage) (O : Preorder (Past i)) (F : Preorder (Next i)) :=
  (∀ x, page b i = some (.inl x) → Handles b i F (earlierName i x)) ∧
  ∀ a, page b i = some (.inr a) → ∀ N : @Input (Past i) O, @Reads i O a N →
    F = @Global.order _ O N

theorem stage (r : Rules b T) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (h : (2 : Cardinal.{0}) ^ ℵ₁ = two)
    (O : Preorder (Past i)) (e : Eligible T i O) :
    ∃ F, Allowed T i O F ∧ Delivers b i O F := by
  let _ := O
  by_cases y : ∃ a, page b i = some (.inr a) ∧ ∃ N : Input (Past i), Reads a N
  · obtain ⟨a,v,N,g⟩ := y
    have en := Global.size ch h (Plan.size h _) e.chain N
    obtain ⟨s,c⟩ := r.listStep facts i O e N en (Global.coded en e.total)
    refine ⟨_,⟨Global.law N,s,c⟩,fun x u => by simp [v] at u,?_⟩
    intro d t M f
    cases v.symm.trans t
    have eq : N = M := atCell_inj (funext fun j => (g j).trans (f j).symm)
    rw [eq]
  have no (a) (m : page b i = some (.inr a)) (N : Input (Past i)) (u : Reads a N) :
      False := y ⟨_,m,_,u⟩
  by_cases w : ∃ x, page b i = some (.inl x)
  · obtain ⟨x,d⟩ := w
    obtain ⟨F,f,g⟩ := r.bStep _ O e (earlierName i x)
    refine ⟨F,f,?_,fun a m N u => (no a m N u).elim⟩
    intro z l
    cases d.symm.trans l
    exact g
  obtain ⟨F,f,_⟩ := r.bStep _ O e (fun _ => ordName (beginAt i) 0 bot_le)
  exact ⟨F,f,fun x d => (w ⟨x,d⟩).elim,fun a m N u => (no a m N u).elim⟩
end
end Neutral.CH
