import PaperII.Preservation

/-! # The precise two theorems and the reduction to five forcing constructions

The witness pair is fixed outside the ground and target quantifiers.
Low and joint cases can be proved on different orders. All higher
indices, including singular ones, follow from the high ground cases. -/
namespace PaperII
open Cardinal Continuum Preparation Moore Moore.Iteration Neutral Logic Product
noncomputable section
variable {θ κ : Cardinal.{0}} {a b : Claim}

def AtCardinal (θ κ : Cardinal.{0}) (a : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Retains R θ ∧ Realizes R a κ

def Joint (θ : Cardinal.{0}) (a b : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Retains R θ ∧ Realizes R a θ ∧ Realizes R b θ

def Labels (θ κ : Cardinal.{0}) : Prop := κ = ℵ₁ ∨ θ ≤ κ ∧ κ ^ ℵ₀ = κ

structure MainTheorems (a b : Claim) : Prop where
  pfa : PhiTree.PFA → Syntax.Holds a.sentence ∧ Syntax.Holds b.sentence
  determine : Syntax.Holds a.sentence → Syntax.Holds b.sentence → Cardinal.continuum.{0} = ℵ_ 2
  positions : ∀ θ, Ground θ → ∀ η, Target.Admissible η → AtIndex θ η a ∧ AtIndex θ η b
  labels : ∀ θ, Ground θ → ∀ κ, Labels θ κ → AtCardinal θ κ a ∧ AtCardinal θ κ b
  high : ∀ θ, θ.IsInaccessible → ∀ κ ≥ θ, κ ^ ℵ₀ = κ → AtCardinal θ κ a ∧ AtCardinal θ κ b
  joint : ∀ θ, θ.IsInaccessible → Joint θ a b

/-- A direct, chain-condition form of the small case. -/
def Low (θ : Cardinal.{0}) (a : Claim) : Prop :=
  ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), CHDom.Frame R θ ∧ Realizes R a ℵ₁

theorem Low.atCardinal (h : θ.IsInaccessible) (l : Low θ a) : AtCardinal θ ℵ₁ a := by
  obtain ⟨R,o,n,f,v⟩ := l
  exact ⟨R,o,n,retains h f,v⟩

theorem AtCardinal.first (d : AtCardinal θ ℵ₁ a) : AtIndex θ 1 a := by
  obtain ⟨R,o,n,f,v⟩ := d
  exact ⟨R,o,n,ℵ₁,f.low,f.low.first,Position.one f.low,v⟩

theorem AtCardinal.second (d : AtCardinal θ θ a) : AtIndex θ 2 a := by
  obtain ⟨R,o,n,f,v⟩ := d
  exact ⟨R,o,n,θ,f.low,f.low.second,Position.two f.low,v⟩

theorem Joint.both (d : Joint θ a b) : AtCardinal θ θ a ∧ AtCardinal θ θ b := by
  obtain ⟨R,o,n,f,v,w⟩ := d
  exact ⟨⟨R,o,n,f,v⟩,⟨R,o,n,f,w⟩⟩

theorem highLabel (h : θ.IsInaccessible) (w : Above θ a)
    (l : θ < κ) (eq : κ ^ ℵ₀ = κ) : AtCardinal θ κ a := by
  obtain ⟨R,o,n,z⟩ := w κ l eq
  exact ⟨R,o,n,retains h z.frame,z.sentence,value z.upper z.lower⟩

theorem assemble
    (smallP : ∀ θ, Ground θ → Low θ P)
    (smallQ : ∀ θ, Ground θ → Low θ Q)
    (joint : ∀ θ, θ.IsInaccessible → Joint θ P Q)
    (highP : ∀ θ, θ.IsInaccessible → Above θ P)
    (highQ : ∀ θ, θ.IsInaccessible → Above θ Q) :
    MainTheorems P Q := by
  have low (θ) (h : Ground θ) :=
    And.intro ((smallP θ h).atCardinal h.1) ((smallQ θ h).atCardinal h.1)
  have high (θ : Cardinal.{0}) (h : θ.IsInaccessible) (κ) (l : θ ≤ κ) (e : κ ^ ℵ₀ = κ) :
      AtCardinal θ κ P ∧ AtCardinal θ κ Q := by
    rcases l.eq_or_lt with rfl|d
    · exact (joint _ h).both
    exact ⟨highLabel h (highP θ h) d e,highLabel h (highQ θ h) d e⟩
  refine ⟨pfa,determine,?_,?_,high,joint⟩
  · intro θ h η adm
    rcases lt_trichotomy η 2 with lt|rfl|gt
    · rcases Target.two lt with rfl|rfl
      · exact (one_pos.not_ge adm.1).elim
      exact ⟨(low θ h).1.first,(low θ h).2.first⟩
    · exact ⟨(joint θ h.1).both.1.second,(joint θ h.1).both.2.second⟩
    exact ⟨at_index h.1 (highP θ h.1) adm gt,at_index h.1 (highQ θ h.1) adm gt⟩
  rintro θ h κ (rfl|⟨l,e⟩)
  · exact low θ h
  exact high θ h.1 κ l e

end
end PaperII
