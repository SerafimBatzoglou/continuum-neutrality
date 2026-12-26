import Moore.SmallMartin

/-!
# A typed properness interface

The auxiliary type X contains distinct condition codes and codes for dense sets.
A single countable-valued closure operation gives a club of countable
sets of parameters. Below each represented condition there is a
condition making each represented dense set predense using only
its represented members.
-/

namespace Moore.PhiTree
open Set Cardinal
open Continuum (Compatible)

def Proper (P : Type) [Preorder P] : Prop :=
  ∃ X : Type, ∃ cond : P → X, ∃ dense : Set P → X, ∃ f : Finset X → Set X,
    Function.Injective cond ∧ (∀ a, (f a).Countable) ∧ ∀ M : Set X, M.Countable →
      (∀ a : Finset X, (↑a : Set X) ⊆ M → f a ⊆ M) →
      ∀ p : P, cond p ∈ M → ∃ q ≤ p,
        ∀ D : Set P, dense D ∈ M → (∀ x, ∃ y ≤ x, y ∈ D) →
          ∀ r ≤ q, ∃ d ∈ D, cond d ∈ M ∧ Compatible r d

def PFA : Prop :=
  ∀ (P : Type) [Preorder P], Proper P → ∀ b : P,
    ∀ (I : Type), #I ≤ ℵ₁ → ∀ D : I → Set P, (∀ i, ∀ p ≤ b, ∃ q ≤ p, q ∈ D i) →
      ∃ G : Set P, G.Nonempty ∧ DirectedOn (· ≥ ·) G ∧ G ⊆ Iic b ∧ ∀ i, ∃ p ∈ G, p ∈ D i

end Moore.PhiTree

