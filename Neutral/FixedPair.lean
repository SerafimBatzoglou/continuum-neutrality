import Neutral.CHResult
import Neutral.Vary
import Neutral.RandomLiteral
import Neutral.BPad
/-! One pair for every case. The clauses below are theorems in their
respective starting universes. They do not equate a statement in an
extension with the same statement in its ground. -/
namespace Neutral
open Moore Logic Continuum Cardinal Ordinal ListStep.Prefix
noncomputable section
variable {a b : Claim} {θ κ : Cardinal.{0}} {R : Type} [Preorder R] [Nonempty R]

def Stable (R : Type) [Preorder R] : Prop :=
  Preparation.Uncollapsed R ∧
    ∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → Target.CofIn R ρ ρ.ord.cof

def Realizes (R : Type) [Preorder R] [Nonempty R] (x : Claim) (κ : Cardinal.{0}) :=
  Boolean.Forces R x ∧ PhiTree.Boolean.continuumEq R κ = ⊤

theorem firstCH (h : θ.IsInaccessible) (o : CHDom.Frame R θ)
    (t : TotalProper R) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (u : Boolean.Forces R a) :
    Target.Effects R θ ∧ Realizes R (first a) ℵ₁ := by
  refine ⟨Target.effects (Iteration.Ground.Prepared.of_inaccessible h)
    (CH.traces t.total) o.chain o.second,?_,Common.ch_value (CH.no_reals t.total ch)⟩
  exact (CHDom.force_iff o).mpr (((CHDom.force_iff o).mp u).left _)

theorem secondCH {T : CH.Tests} (rules : CH.Rules b T)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (pow : (2 : Cardinal.{0}) ^ ℵ₁ = ℵ_ 2) :
    let _ := (CH.iterate b T).last
    Stable CH.Whole ∧ Realizes CH.Whole (second b) ℵ₁ := by
  let _ := (CH.iterate b T).last
  have o := CH.result rules ch pow
  exact ⟨⟨o.cards,o.cof⟩,o.literal,o.ch⟩

/-- Starting in a CH model of the first ALM sentence also works.
The second forcing is free to destroy that sentence. -/
theorem afterA (m : ALM.Inputs a b) {T : CH.Tests} (rules : CH.Rules b T)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (u : a.TrueIn) :
    let _ := (CH.iterate b T).last
    (first a).TrueIn ∧ Stable CH.Whole ∧ Realizes CH.Whole (second b) ℵ₁ := by
  refine ⟨?_,secondCH rules ch (ALM.count m u)⟩
  exact (Claim.disjunction_ok ..).mpr (.inl u)

/-- Boolean translation of the published B-special theorem for the
product indexed by ℕ × Index κ. Only the full-height case is assumed. -/
theorem randomPhi (κ : Cardinal.{0}) (h : BName.FullHeight (Random.OrderP κ)) :
    Boolean.Forces (Random.OrderP κ) phi :=
  BName.literal (Random.Condition.ccc (Random.prob κ)) (BName.colored h)

structure FixedPair (a b P Q : Claim) : Prop where
  exactSize : P.TrueIn → Q.TrueIn → (𝔠 : Cardinal.{0}) = ℵ_ 2
  joint : PhiTree.PFA → P.TrueIn ∧ Q.TrueIn
  firstSmall : ∀ {θ : Cardinal.{0}} {R : Type} [Preorder R] [Nonempty R],
    θ.IsInaccessible → CHDom.Frame R θ → TotalProper R → (𝔠 : Cardinal.{0}) = ℵ₁ →
      Boolean.Forces R a → Target.Effects R θ ∧ Realizes R P ℵ₁
  secondSmall : ∀ {T : CH.Tests}, CH.Rules b T → (𝔠 : Cardinal.{0}) = ℵ₁ →
    (2 : Cardinal.{0}) ^ ℵ₁ = ℵ_ 2 →
      let _ := (CH.iterate b T).last
      Stable CH.Whole ∧ Realizes CH.Whole Q ℵ₁
  treeReduction : AllBSpecial → Syntax.Holds Syntax.phi
  firstLarge : ∀ κ : Cardinal.{0}, PhiTree.PFA → ℵ_ 2 < κ →
    Target.OmegaList Unit κ → BName.FullHeight (Random.OrderP κ) →
      Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) P κ
  secondLarge : ∀ θ κ, θ < κ → Target.Ready Unit θ κ →
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Target.Effects R θ ∧ Realizes R Q κ

theorem fixed (m : ALM.Inputs a b) : FixedPair a b (first a) (second b) where
  exactSize := ALM.pair m
  joint h := Compact.pfa_joint h a b
  firstSmall := firstCH
  secondSmall := secondCH
  treeReduction := AllBSpecial.literal
  firstLarge κ p l r pub := by
    obtain ⟨_,k,c,e,v,_⟩ := Random.literalP p l r (randomPhi _ pub) a
    exact ⟨⟨k,c⟩,v,e⟩
  secondLarge θ κ l r := by
    obtain ⟨R,o,n,k,z,v⟩ := Boolean.path l r b
    exact ⟨R,o,n,k,v,z.2.2.2.2⟩

theorem exists_fixed (m : ALM.Inputs a b) : ∃ P Q, FixedPair a b P Q :=
  ⟨_,_,fixed m⟩
end
end Neutral
