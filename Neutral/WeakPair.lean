import Neutral.FixedPair
import Neutral.SmallCube
import Neutral.CombineDeck
/-! The prepared-model clauses for the weaker assumption.
Both the trivial and the ω₁-coordinate cubes use the same list
construction. The preparation itself is a separate argument. -/
namespace Neutral
open Moore Moore.Iteration Logic Cardinal Continuum
noncomputable section

structure Available : Prop where
  small : Random.BothCubes
  reading : Compact.Deck.SolvesDecks

namespace Available
variable {κ : Cardinal.{0}}

theorem joint (h : Available) (a b : Claim) :
    (first a).TrueIn ∧ (second b).TrueIn :=
  Random.weak_joint h.small (Compact.Deck.solves h.reading) a b

theorem high (h : Available) (lt : ℵ_ 2 ≤ κ) (r : Target.OmegaList Unit κ) (a : Claim) :
    Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) (first a) κ := by
  have i := (aleph0_le_aleph _).trans lt
  have pow := Target.unit_power r
  have cc := Random.Condition.ccc (Random.prob κ)
  have o := Random.outcome i pow
  have size : ℵ₁ ≤ #(ℕ × Index κ) := by
    have sub : #(Index κ) ≤ #(ℕ × Index κ) :=
      mk_le_of_injective (f := fun j => ((0 : ℕ),j)) (fun _ _ e => congrArg Prod.snd e)
    rw [mk_ord_toType] at sub
    exact (aleph_le_aleph.mpr one_le_two).trans (lt.trans sub)
  have tree : Boolean.Forces (Random.OrderP κ) phi :=
    Random.phi_of_budgeted (Random.Pull.budget size h.small.2)
  have dep : Boolean.Forces (Random.OrderP κ) Dependency.dClaim :=
    DBool.closed o (DBool.of_solves (Compact.Deck.solves h.reading)
      (Random.second cc).firstRegular)
  exact ⟨⟨fun _ l => preserved_above isRegular_aleph_one aleph0_lt_aleph_one
    (ChainCondition.ccc_iff.mpr cc) (aleph_one_le_iff.mpr l),
    fun _ => Target.ccc_keeps cc⟩,Boolean.first_large o tree dep,Random.continuum i pow⟩

theorem fixed (a b : Claim) (m : ALM.Inputs a b) :
    ∃ P Q : Claim, FixedPair a b P Q ∧
      (Available → P.TrueIn ∧ Q.TrueIn ∧ (𝔠 : Cardinal.{0}) = ℵ_ 2) ∧
      (Available → ∀ κ : Cardinal.{0}, ℵ_ 2 ≤ κ → Target.OmegaList Unit κ →
        Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) P κ) := by
  refine ⟨_,_,Neutral.fixed m,?_,fun h _ t r => h.high t r a⟩
  intro h
  obtain ⟨p,q⟩ := h.joint a b
  exact ⟨p,q,(Neutral.fixed m).exactSize p q⟩

end Available
end
end Neutral
