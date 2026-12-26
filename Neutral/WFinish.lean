import Neutral.WResult
/-! Reading the old schedule in the outer universe. Neither a
ground-set predicate on all sets nor an internal forcing theorem
is used. The four pieces of transported data are explicit. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}


def Recorded : Data → Prop
  | ⟨.compact,p⟩ => ¬ (readDeck p).Valid ∨ ∃ v : (readDeck p).Valid,
      Compact.Shard.Arrives ((readDeck p).request v)
  | ⟨.zero,p⟩ => Log (tree p)
  | ⟨.wide,p⟩ => Log (tree p)

theorem received {k : Kind} {p : Cells k → Prop} (h : Recorded ⟨k,p⟩) :
    Receipt k p := by
  cases k
  · intro v
    exact h.elim (fun n => (n v).elim) fun ⟨_,t⟩ => t
  · exact read_log h
  exact read_log h

/-- N indexes ground names for tables, S indexes stages. Inputs are
the naming theorem, the old assignment of stages, the projection
of the generic filter and the record supplied by each local step. -/
structure Transport (N S : Type) where
  value : N → Data
  stage : N → S
  localData : S → Data
  names : Function.Surjective value
  projection : ∀ n, value n = localData (stage n)
  records : ∀ i, Recorded (localData i)

variable {N S : Type}
theorem arrive (d : Transport N S) : Jobs.All := by
  intro k p
  obtain ⟨n,e⟩ := d.names ⟨k,p⟩
  apply received
  rw [← e,d.projection]
  exact d.records _

theorem finish (d : Transport N S) {a b : Logic.Claim} (m : ALM.Inputs a b) :
    (Logic.first a).TrueIn ∧ (Logic.second b).TrueIn ∧ (𝔠 : K) = ℵ_ 2 ∧
    ∀ κ : K, ℵ_ 2 ≤ κ → Target.OmegaList Unit κ →
      Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) (Logic.first a) κ := by
  have g := Jobs.available (arrive d)
  obtain ⟨u,v⟩ := g.joint a b
  exact ⟨u,v,(Neutral.fixed m).exactSize u v,fun _ l k => g.high l k a⟩

end
end Neutral.Long.Weak
