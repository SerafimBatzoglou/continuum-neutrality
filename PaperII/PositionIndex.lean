import PaperII.PositionOrdinals

/-! # The exact final index of the adjusted cardinal -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

open Preparation
open Moore.Iteration (SecondUncountable)
variable {R : Type} [Preorder R] {β η : O} {F : O → K}

/-- A small Boolean name on a bounded rectangle of ordinals. -/
abbrev Table (P : Type) [Preorder P] (β : O) (κ : K) :=
  (β+1).ToType → (κ.ord+1).ToType → Value P

def tabulate (v : O → O → Value P) : Table P β κ :=
  fun i j => v i.toOrd.val j.toOrd.val

def lookup (t : Table P β κ) (i ξ : O) : Value P :=
  if h : i ≤ β ∧ ξ ≤ κ.ord then
    t (Ordinal.ToType.mk ⟨i,Order.lt_succ_iff.mpr h.1⟩)
      (Ordinal.ToType.mk ⟨ξ,Order.lt_succ_iff.mpr h.2⟩)
  else ⊥

theorem Enumeration.tabulate {v : O → O → Value P} (s : Enumeration P θ κ β v)
    (i ξ : O) (l : i ≤ β) (p : P) :
    (lookup (Position.tabulate (β := β) (κ := κ) v) i ξ).atCond p ↔ (v i ξ).atCond p := by
  by_cases e : ξ ≤ κ.ord
  · simp [lookup,Position.tabulate,l,e,Ordinal.ToType.toOrd]
  rw [lookup,dite_eq_right (fun b => e b.2)]
  exact ⟨fun h => False.elim h,fun h => (e (s.bounds l h).2).elim⟩

/-- The closed interval of initial ordinals from θ to κ has order
type β+1. At θ = ℵ₀ this is the assertion κ = ℵ_β in the extension. -/
def Indexed (P : Type) [Preorder P] (θ κ : K) (β : O) : Prop :=
  ∃ t : Table P β κ, Enumeration P θ κ β (lookup t)

theorem Enumeration.indexed {v : O → O → Value P} (s : Enumeration P θ κ β v) :
    Indexed P θ κ β := by
  refine ⟨Position.tabulate v,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p => (s.tabulate _ _ bot_le p).mpr (s.first p)
  · exact fun p => (s.tabulate _ _ le_rfl p).mpr (s.last p)
  · intro i d p
    obtain ⟨q,e,ξ,g⟩ := s.total i d p
    exact ⟨q,e,ξ,(s.tabulate _ _ d q).mpr g⟩
  · intro p i ξ ν l h k
    exact s.unique _ _ _ _ l ((s.tabulate _ _ l p).mp h) ((s.tabulate _ _ l p).mp k)
  · intro p i j ξ ν l d h k
    exact s.increasing _ _ _ _ _ l d ((s.tabulate _ _ (l.le.trans d) p).mp h)
      ((s.tabulate _ _ d p).mp k)
  · intro p i ξ l h
    exact s.initial _ _ _ l ((s.tabulate _ _ l p).mp h)
  intro ξ l u p g
  obtain ⟨q,d,i,e,b⟩ := s.exhaustive _ l u p g
  exact ⟨q,d,i,e,(s.tabulate _ _ e q).mpr b⟩

theorem Prepared.index [Nonempty P] (s : Prepared P θ κ β) : Indexed P θ κ β := by
  obtain ⟨F,b⟩ := s.scale
  exact (b.toInterval.enumerate (s.protects.keep _ le_rfl) s.preserved).indexed

theorem Prepared.finalIndex [Nonempty P] [Nonempty R] (s : Prepared P θ κ β)
    (h : θ.IsInaccessible) (π : Projection R P) (onto : Function.Surjective π.proj)
    (cc : π.QuotientCC θ) (low : SecondUncountable R θ) :
    Preserved R κ ∧ Indexed R ℵ₀ κ (2+β) := by
  obtain ⟨a,F,b⟩ := s.transfer h π onto cc low
  exact ⟨a,(b.enumerate countable_preserved a).indexed⟩

/-- Prepare any admissible position strictly above 2 without a
continuum-function hypothesis. State the exact property needed from
the subsequent forcing as a quotient chain condition. -/
theorem adjustedPosition (h : θ.IsInaccessible) (d : Neutral.Target.Admissible η) (l : 2 < η) :
    ∃ (β : O), 0 < β ∧ 2 + β = η ∧
      ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (κ : K),
        Prepared P θ κ β ∧ Indexed P θ κ β ∧
        ∀ (R : Type) [Preorder R] [Nonempty R] (π : Projection R P),
          Function.Surjective π.proj → π.QuotientCC θ → SecondUncountable R θ →
          Preserved R κ ∧ Indexed R ℵ₀ κ η := by
  rcases adjustment h d with rfl|rfl|⟨β,pos,rfl,P,ord,ne,κ,s⟩
  · exact (one_lt_two.asymm l).elim
  · exact (lt_irrefl _ l).elim
  exact ⟨β,pos,rfl,P,ord,ne,κ,s,s.index,fun _ _ _ => s.finalIndex h⟩


end PaperII.Position
end
