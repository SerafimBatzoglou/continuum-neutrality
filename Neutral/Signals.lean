import Neutral.Mass
/-! Tests for tree validity, list validity and all residual
probabilities using only weights of countable expressions and
suprema of families indexed by finite subsets. -/
namespace Neutral.Jobs
open Random Moore Moore.PhiTree Moore.Branches Set
open Continuum (Value)
open scoped Classical ENNReal
noncomputable section
variable {J : Type}

abbrev Space (J : Type) := Condition (cube J)
abbrev Record (J : Type) := Level → Node → ℕ → Cut J
def row (Z : Record J) : Rows (Space J) := fun i x => fromCuts (Z i x)
def incl (a b : Event J) := weight a ≤ weight (a ⊓ b)
def below {I : Type} (a : Event J) (V : I → Event J) :=
  weight a ≤ finiteBound fun i => a ⊓ V i

variable {T : Input (Space J)} {L : Listing (Space J)}

def Legal (T : Input (Space J)) :=
  (∀ x, incl (placed T x) (edgeVal T x x)) ∧
  (∀ x y, incl (edgeVal T x y) (placed T x ⊓ placed T y)) ∧
  (∀ x y, incl (edgeVal T x y) (Value.const _ (x.1 ≤ y.1))) ∧
  (∀ x y z, incl (edgeVal T x y ⊓ edgeVal T y z) (edgeVal T x z)) ∧
  (∀ x y z, x.1 = y.1 → incl (edgeVal T x z ⊓ edgeVal T y z) (Value.const _ (x = y))) ∧
    ∀ x i, i ≤ x.1 → below (placed T x) (fun y : lowerSet i => edgeVal T y.val x)

theorem legal (T : Input (Space J)) : Legal T ↔ TreeLaw T := by
  rw [← laws]
  simp only [Legal,Laws,incl,below,← Random.compare,← compare_join]

def Sound (T : Input (Space J)) (U : Rows (Space J)) :=
  (∀ i x, incl (U i x) (placed T x)) ∧
  (∀ i x y, x.1 ≤ y.1 → incl (U i x ⊓ U i y) (edgeVal T x y)) ∧
    ∀ i x j, below (U i x) (fun y : lowerSet j => U i y.val)

theorem sound (T : Input (Space J)) (U : Rows (Space J)) : Sound T U ↔ Good T U := by
  simp only [Sound,Good,incl,below,← Random.compare,← compare_join]

theorem save (e : Entries T L) : ∃ z, row z = closeList L ∧ Sound T (row z) := by
  choose Z h using fun i x => cut_onto (closeList L i x)
  have t : row Z = closeList L := funext fun i => funext (h i)
  exact ⟨Z,t,t.symm ▸ (sound T _).mpr (good e)⟩

def stays (T : Input (Space J)) (U : Rows (Space J)) (x : Node) :=
  placed T x ⊓ (⨆ i : Iio x.1, U i.val x)ᶜ
def directedCost (T : Input (Space J)) (U : Rows (Space J)) (x y : Node) :=
  (weight ((stays T U x ⊓ stays T U y) ⊓ edgeVal T x y)).toReal
def fees (T : Input (Space J)) (U : Rows (Space J)) (x y : Node) :=
  directedCost T U x y + directedCost T U y x

theorem fees_eq (h : TreeLaw T) (e : Entries T L) :
    fees T (closeList L) = cost (residual h L) := by
  have d (x y) : directedCost T (closeList L) x y =
      (cube J).real (area (residual h L) x y) := by
    change (weight ((keep T L x ⊓ keep T L y) ⊓ edgeVal T x y)).toReal = _
    rw [← link_eq h e,weight_eq (area_rep _ _ _)]
    rfl
  funext x y
  rw [fees,d,d,cost]

end
end Neutral.Jobs
