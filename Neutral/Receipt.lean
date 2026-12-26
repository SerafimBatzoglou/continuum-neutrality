import Neutral.Job
/-! The part of a generic object needed later. The random case
only asks for a directed family of finite conditions. -/
namespace Neutral.Jobs
open Moore Moore.Reading Moore.PhiTree Moore.Branches Cardinal Set Compact
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod)
open scoped Classical
noncomputable section

variable {J : Type}

def Trials (T : Input (Random.Condition (Random.cube J))) :=
  ∀ h : TreeLaw T, ∃ L, Entries T L ∧ ∃ lab, ∃ G : Set (Random.Trial (residual h L) lab),
    Random.Trial.Meets G

def Receipt : (k : Kind) → (Cells k → Prop) → Prop
  | .compact, p => ∀ v : (readDeck p).Valid, Shard.Arrives ((readDeck p).request v)
  | .zero, p => Trials (tree p)
  | .wide, p => Trials (tree p)

def All := ∀ k p, Receipt k p

theorem answers (h : ∀ p : TreeBits J → Prop, Trials (tree p)) :
    Random.Budgeted (Random.cube J) := by
  intro T law
  obtain ⟨p,rfl⟩ := all_trees T
  obtain ⟨L,e,lab,G,g⟩ := h p law
  exact ⟨L,e,lab,Random.Trial.total g⟩

theorem available (h : All) : Available := by
  refine ⟨⟨answers (h .zero),answers (h .wide)⟩,?_⟩
  intro d v
  obtain ⟨p,rfl⟩ := all_decks d
  obtain ⟨a,b,c,ma,ab,bc,_,_,g⟩ := h .compact p v
  exact ⟨a,b,c,g.solution ma ab bc⟩

theorem fixed {a b : Logic.Claim} (m : ALM.Inputs a b) :
    ∃ P Q : Logic.Claim, FixedPair a b P Q ∧
      (All → P.TrueIn ∧ Q.TrueIn ∧ (𝔠 : Cardinal.{0}) = ℵ_ 2) ∧
      (All → ∀ κ : Cardinal.{0}, ℵ_ 2 ≤ κ → Target.OmegaList Unit κ →
        Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) P κ) := by
  obtain ⟨P,Q,w,j,u⟩ := Available.fixed a b m
  exact ⟨P,Q,w,fun h => j (available h),fun h => u (available h)⟩

end
end Neutral.Jobs
