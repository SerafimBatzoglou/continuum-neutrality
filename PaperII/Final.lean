import PaperII.Actual
import PaperII.QOnly
import PaperII.HighRandomFinal

/-! # Two individually continuum-neutral principles determine the continuum

The fixed pair works for all grounds and targets in the statement.
The last theorem also exposes model validity and the literal
satisfaction conditions of the witnesses. -/
open scoped Flypitch bSet
namespace PaperII
open Cardinal Continuum Preparation Moore Moore.Iteration Neutral Logic Product
noncomputable section

theorem main : MainTheorems P Q :=
  remaining HighRandom.above

theorem solution : ∃ a b : Claim, MainTheorems a b ∧ InaccessibleCases b :=
  ⟨P,Q,main,qOnly⟩

/-- For P, as for Q, every index from 2 up already works from inaccessibility. -/
theorem upperPositions (θ : Cardinal.{0}) (h : θ.IsInaccessible) (η : Ordinal.{0})
    (a : Target.Admissible η) (l : 2 ≤ η) : AtIndex θ η P ∧ AtIndex θ η Q := by
  rcases l.eq_or_lt with e|g
  · rw [← e]
    exact ⟨(main.joint θ h).both.1.second,(main.joint θ h).both.2.second⟩
  exact ⟨at_index h (HighRandom.above θ h) a g,qOnly.positions θ h η a⟩

/-- A single nontrivial Boolean model, with explicit truth values. -/
structure Witness (R : Type) [Preorder R] [Nonempty R]
    (θ κ : Cardinal.{0}) (s : Claim) : Prop where
  nontrivial : (⊥ : Value R) < ⊤
  zfc : Fol.all_forced_in ⊤ (_root_.V (Value R)) ZFC
  firstTwo : SecondUncountable R θ
  kept : Preserved R κ
  literal : Fol.boolean_realize_sentence (_root_.V (Value R))
    (PhiTree.Boolean.closed s.sentence) = ⊤
  continuum : PhiTree.Boolean.continuumEq R κ = ⊤

def PositionModel (θ : Cardinal.{0}) (η : Ordinal.{0}) (s : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (κ : Cardinal.{0}),
    Witness R θ κ s ∧ Position.Indexed R ℵ₀ κ η

def CardinalModel (θ κ : Cardinal.{0}) (s : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Witness R θ κ s ∧ Retains R θ

def JointModel (θ : Cardinal.{0}) (a b : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
    Witness R θ θ a ∧ Witness R θ θ b ∧ Retains R θ

variable {θ κ : Cardinal.{0}} {η : Ordinal.{0}} {a b : Claim}

theorem positionModel (x : AtIndex θ η a) : PositionModel θ η a := by
  obtain ⟨R,o,n,μ,h,k,i,u,v⟩ := x
  exact ⟨R,o,n,μ,⟨(model R).1,(model R).2,h,k,u,v⟩,i⟩

theorem cardinalModel (d : Labels θ κ) (x : AtCardinal θ κ a) :
    CardinalModel θ κ a := by
  obtain ⟨R,o,n,h,u,v⟩ := x
  have k : Preserved R κ := by
    rcases d with rfl|d
    · exact h.low.first
    exact h.cardinals _ d.1
  exact ⟨R,o,n,⟨(model R).1,(model R).2,h.low,k,u,v⟩,h⟩

theorem jointModel (x : Joint θ a b) : JointModel θ a b := by
  obtain ⟨R,o,n,h,⟨u,v⟩,y,z⟩ := x
  exact ⟨R,o,n,⟨(model R).1,(model R).2,h.low,h.low.second,u,v⟩,
    ⟨(model R).1,(model R).2,h.low,h.low.second,y,z⟩,h⟩

/-- Both theorems with explicit Boolean models. The parameter θ
appears only inside the assertions about the forcings. -/
theorem explicitModels :
    ∃ a b : Claim,
      (PhiTree.PFA → TrueAtH a ∧ TrueAtH b) ∧
      (TrueAtH a → TrueAtH b → Cardinal.continuum.{0} = ℵ_ 2) ∧
      (∀ θ, Ground θ → ∀ η, Target.Admissible η →
        PositionModel θ η a ∧ PositionModel θ η b) ∧
      (∀ θ, Ground θ → ∀ κ, Labels θ κ →
        CardinalModel θ κ a ∧ CardinalModel θ κ b) ∧
      (∀ θ, θ.IsInaccessible → JointModel θ a b) ∧
      (∀ θ, θ.IsInaccessible → ∀ κ ≥ θ, κ ^ ℵ₀ = κ →
        CardinalModel θ κ a ∧ CardinalModel θ κ b) ∧
      (∀ θ, θ.IsInaccessible → ∀ η, Target.Admissible η → PositionModel θ η b) ∧
      (∀ θ, θ.IsInaccessible → ∀ κ, Labels θ κ → CardinalModel θ κ b) ∧
      (∀ θ, θ.IsInaccessible → ∀ η, Target.Admissible η → 2 ≤ η → PositionModel θ η a) := by
  refine ⟨P,Q,atH.1,atH.2,?_,?_,fun θ h => jointModel (main.joint θ h),?_,?_,?_,?_⟩
  · intro θ h η d
    exact (main.positions θ h η d).imp positionModel positionModel
  · intro θ h κ d
    exact (main.labels θ h κ d).imp (cardinalModel d) (cardinalModel d)
  · intro θ h κ l k
    have d : Labels θ κ := Or.inr ⟨l,k⟩
    exact (main.high θ h κ l k).imp (cardinalModel d) (cardinalModel d)
  · exact fun θ h η d => positionModel (qOnly.positions θ h η d)
  · exact fun θ h κ d => cardinalModel d (qOnly.labels θ h κ d)
  exact fun θ h η d l => positionModel (upperPositions θ h η d l).1

end
end PaperII

/-! ## The branch and reading sentences in the upper constructions

Extract the intermediate sentences directly from the same constructions,
before taking the disjunctions defining P and Q. The two assertions share
a single model at the second uncountable cardinal. -/
namespace PaperII
open Cardinal Continuum Moore Neutral Neutral.Logic Neutral.Long
noncomputable section
namespace Branch
open HighPath

theorem both {θ : K} (h : θ.IsInaccessible) : Joint θ phi psi := by
  let g := initial θ
  let _ := (Forest.program g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have o := (Forest.program g).outcome h (Scheme.compact_adds (Forest.adds g))
  have c := Product.value o.upper o.lower
  exact ⟨_,_,_,retains h ⟨o.chain,o.second⟩,⟨Forest.phi o (Forest.certified g h),c⟩,
    Display.psi (answers (Forest.scheme g) h) o,c⟩

open HighRandom in
theorem trees {θ : K} (h : θ.IsInaccessible) : Product.Above θ phi := by
  let g := Rain.scheme θ
  let _ := (Forest.program g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have m := (Forest.program g).outcome h (Scheme.compact_adds (Forest.adds g))
  have tr := Neutral.Local.of_proper ((Forest.program g).prepared h).2.1
  intro μ l e
  have o := outcome tr h ⟨m.chain,m.second⟩ m.size l.le e.le
  have z : ℵ₁ ≤ #(Space μ) := by
    apply (aleph_one_le_iff.mpr (h.aleph0_lt.trans l)).trans
    have y : #(Index μ) ≤ #(Space μ) :=
      mk_le_of_injective (f := fun i => (0,i)) (fun _ _ t => (Prod.mk.inj t).2)
    exact (mk_ord_toType μ).ge.trans y
  exact ⟨_,_,_,⟨o.chain,o.second⟩,o.upper,o.lower,Forest.phi o (Rain.certified h (Space μ) z)⟩

theorem readings {θ : K} (h : θ.IsInaccessible) : Product.Above θ psi := by
  intro κ lt pow
  obtain ⟨R,s,n,u⟩ := HighSecond.achieves (Iteration.Ground.Prepared.of_inaccessible h) lt pow.le
  exact ⟨R,s,n,⟨u.1.chain,u.1.second⟩,u.1.upper,u.1.lower,u.2.2.1⟩

end Branch

theorem branchModels :
    (PhiTree.PFA → TrueAtH phi ∧ TrueAtH psi) ∧
    (TrueAtH phi → Cardinal.continuum.{0} ≠ ℵ₁) ∧
    (TrueAtH phi → TrueAtH psi → Cardinal.continuum.{0} = ℵ_ 2) ∧
    ∀ θ, θ.IsInaccessible →
      JointModel θ phi psi ∧
      (∀ κ ≥ θ, κ ^ ℵ₀ = κ → CardinalModel θ κ phi ∧ CardinalModel θ κ psi) ∧
      (∀ η, Target.Admissible η → 2 ≤ η → PositionModel θ η phi ∧ PositionModel θ η psi) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [TrueAtH,actualH]
    exact branchPair.1
  · simp only [TrueAtH,actualH]
    exact Syntax.phi_not_CH
  · simp only [TrueAtH,actualH]
    exact branchPair.2
  intro θ h
  have j := Branch.both h
  refine ⟨jointModel j,?_,?_⟩
  · intro κ l e
    have d : Labels θ κ := Or.inr ⟨l,e⟩
    refine And.imp (cardinalModel d) (cardinalModel d) ?_
    rcases l.eq_or_lt with rfl|lt
    · exact j.both
    exact ⟨highLabel h (Branch.trees h) lt e,highLabel h (Branch.readings h) lt e⟩
  intro η a l
  refine And.imp positionModel positionModel ?_
  rcases l.eq_or_lt with rfl|gt
  · exact ⟨j.both.1.second,j.both.2.second⟩
  exact ⟨Product.at_index h (Branch.trees h) a gt,Product.at_index h (Branch.readings h) a gt⟩

end
end PaperII
