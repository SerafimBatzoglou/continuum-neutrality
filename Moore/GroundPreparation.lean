import Moore.GroundDiamond

/-!
# Boolean outcome of the one-step preparation

CH and the requested upper cardinal arithmetic are assumed in the
initial inaccessible model. The statement is in terms of regular-open
values and graph names on one explicit partial order.
-/

namespace Moore.Iteration.Ground.Add

open Cardinal Set Continuum
open Continuum.Preparation (Enumerates)
open scoped Classical
noncomputable section

variable {θ κ : K}

structure Result (θ κ : K) : Prop where
  inhabited : Nonempty (Poset κ)
  size : #(Poset κ) ≤ κ
  closed : ShortClosed ℵ₁ (Poset κ)
  chain : ChainCondition (ℵ_ 2) (Poset κ)
  retained : Retained (Poset κ) θ
  names : FunctionList (Poset κ) θ κ
  ch : Enumerates (Poset κ) ℵ₀ ℵ₁
  upper : Enumerates (Poset κ) ℵ₁ κ
  lower : Separate (Poset κ) κ
  diamond : Diamond (Poset κ)

theorem prepare (h : θ.IsInaccessible) (ch : (2 ^ ℵ₀ : K) = ℵ₁)
    (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) : Result θ κ := by
  have hi := (Prepared.of_inaccessible h).large
  have le := hi.trans lt
  have sm := size le.le (pow _ h.aleph0_lt)
  have cc : ChainCondition (ℵ_ 2) (Poset κ) := chain ch
  have cl : ShortClosed ℵ₁ (Poset κ) := A.shortClosed
  obtain ⟨card,names⟩ := prepare_arithmetic h lt pow cl cc sm
  have inf := h.aleph0_lt.le.trans lt.le
  obtain ⟨x⟩ := Index.nonempty inf
  have wide : ChainCondition θ (Poset κ) := fun f => cc.many f (by
    rw [mk_ord_toType,← succ_mu]
    exact Order.succ_le_of_lt hi)
  have up : Enumerates (Poset κ) ℵ₁ κ := Enumerates.of_small
    (names_bound inf lt.le pow sm wide ((mk_ord_toType ℵ₁).trans_lt hi)) id
    (fun f p => ⟨p,le_rfl,f,fun _ _ _ => Iff.rfl⟩)
  exact ⟨⟨A.make ∅ countable_empty (fun _ => Classical.choice mu_nonempty)⟩,
    sm,cl,cc,card,names,ch_in ch,up,separate κ,diamond x ch⟩

end
end Moore.Iteration.Ground.Add
