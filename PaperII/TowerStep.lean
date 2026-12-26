import PaperII.HighPathHull

/-! # Countable families of models used by the two CH constructions

Use gaps even at limit indices. A later model can be required to
reflect countably many statements about each earlier interval.
An interval is given by its set of models, ordered by inclusion. -/
namespace PaperII.Towers
open Moore.Iteration.Skolem Set
open scoped Classical
noncomputable section

abbrev Family (X : Type) := Set (Set X)
abbrev Knows (X : Type) := Family X → Set X → Prop

def Suitable {X : Type} (K : Knows X) := ∀ a, a.Countable → Often (K a)

structure Chain {X J : Type} [LinearOrder J] (ok : Set X → Prop) (K : Knows X)
    (M : J → Set X) : Prop where
  good : ∀ j, ok (M j)
  count : ∀ j, (M j).Countable
  mono : Monotone M
  prior : ∀ i j k, i ≤ j → j ≤ k → K (M '' Ico i j) (M k)

def generic {P Q : Type} (O : Preorder P) (m : Set (HighPath.Tag P Q)) (p : P) :=
  HighPath.Generic O (HighPath.Tag.past ⁻¹' m) (HighPath.Tag.before ⁻¹' m) p

def lifted {P Q : Type} (F : Preorder Q) (m : Set (HighPath.Tag P Q)) (q : Q) :=
  HighPath.Generic F (HighPath.Tag.next ⁻¹' m) (HighPath.Tag.after ⁻¹' m) q

/-- Local tower extension on a dense subset. The order of the letters
will be used to mix these extensions at a fixed initial segment. -/
def TowerStep {P E : Type} (O : Preorder P) (F : Preorder (P × Option E)) :=
  ∃ (ok : Set (HighPath.Tag P (P × Option E)) → Prop)
      (K : Knows (HighPath.Tag P (P × Option E))), Often ok ∧ Suitable K ∧
    ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
      (M : J → Set (HighPath.Tag P (P × Option E))), Chain ok K M →
      ∀ x, HighPath.Tag.next x ∈ M ⊥ → ∀ r, O.le r x.1 → (∀ j, generic O (M j) r) →
        ∃ s, O.le s r ∧ ∃ a, F.le (s,a) x ∧ ∀ j, lifted F (M j) (s,a)


structure Meets {P : Type} (O : Preorder P) (A : Set P) (D : Set (Set P)) (G : Set P) : Prop where
  sub : G ⊆ A
  directed : ∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, O.le z x ∧ O.le z y
  up : ∀ x ∈ G, ∀ y ∈ A, O.le x y → y ∈ G
  hits : ∀ d ∈ D, (∀ x, ∃ y, O.le y x ∧ y ∈ d) → ∃ x ∈ G, x ∈ d

open HighPath (Tag)

abbrev Checks (P E : Type) := Set (Tag P (P × Option E)) → P → Prop

/-- The lifted filter and the letter are fixed before seeing the
lower bound. The master predicate used for the outer models may vary. -/
def Common {P E : Type} (O : Preorder P) (F : Preorder (P × Option E))
    (master : Checks P E) :=
  ∃ (ok : Set (Tag P (P × Option E)) → Prop) (K : Knows (Tag P (P × Option E))),
    Often ok ∧ Suitable K ∧
    ∀ M : ℕ → Set (Tag P (P × Option E)), Chain ok K M →
    ∀ G : Set P, Meets O (Tag.past ⁻¹' M 0) (Tag.before ⁻¹' M 0) G →
    ∀ x, Tag.next x ∈ M 0 → x.1 ∈ G →
      ∃ H, Meets F (Tag.next ⁻¹' M 0) (Tag.after ⁻¹' M 0) H ∧ x ∈ H ∧
        ∃ a, ∀ r, (∀ p ∈ G, O.le r p) → (∀ n, master (M (n+1)) r) →
          ∀ y ∈ H, F.le (r,a) y

end
end PaperII.Towers
