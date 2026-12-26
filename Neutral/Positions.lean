import Neutral.Arithmetic
import Moore.IterationCollapse

/-! Indexing the surviving infinite cardinals. The large ground
label is an ordinal. Its final index is counted from the new ℵ₂. -/
namespace Neutral.Target
open Cardinal Ordinal Set Continuum Preparation Moore.Iteration
open Continuum.Value (some_at)
noncomputable section
variable {P : Type} [Preorder P] {θ κ : K}

/-- A surviving uncountable initial ordinal, phrased directly as
absence of a shorter surjection below any condition. -/
def Initial (P : Type) [Preorder P] (ξ : O) : Prop :=
  ∀ α < ξ, ∀ p : P, ∀ f : α.ToType → ξ.ToType → Value P,
    (∀ i, (⨆ y, f i y).atCond p) →
    (∀ q ≤ p, ∀ i y z, (f i y).atCond q → (f i z).atCond q → y = z) →
    ¬ ∀ y, (⨆ i, f i y).atCond p

theorem old [Nonempty P] {ξ : O} (s : Initial P ξ) : ξ.card.ord = ξ := by
  refine (ord_card_le _).eq_of_not_lt ?_
  intro lt
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType ξ.card).trans (mk_toType ξ).symm)
  obtain ⟨p⟩ := ‹Nonempty P›
  exact s _ lt p (fun i y => Value.const _ (e i = y))
    (fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,e i,rfl⟩)
    (fun _ _ _ _ _ a b => Eq.trans (Eq.symm a) b)
    (fun y => (some_at ..).mpr fun q _ => ⟨q,le_rfl,e.symm y,e.apply_symm_apply y⟩)

theorem collapsed_between [Nonempty P] (s : SecondUncountable P θ)
    (l : ℵ₁ < κ) (k : κ < θ) : ¬ Preserved P κ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨f,h⟩ := s.collapse κ.ord
    ((isRegular_aleph_one.ord_pos).trans (ord_lt_ord.mpr l)) (ord_lt_ord.mpr k)
  exact fun b => b _ (ord_lt_ord.mpr l) p f (h p).1
    (fun q _ => (h q).2.1) (h p).2.2

def Final (δ α : O) : K := if α < 2 then ℵ_ α else ℵ_ (δ + (α - 2))

theorem two {α : O} (h : α < 2) : α = 0 ∨ α = 1 := by
  rw [show (2 : O) = Order.succ 1 by rw [Order.succ_eq_add_one,one_add_one_eq_two]] at h
  rcases (Order.lt_succ_iff.mp h).eq_or_lt with e|l
  · exact Or.inr e
  rw [show (1 : O) = Order.succ 0 by rw [Order.succ_eq_add_one,zero_add]] at l
  exact Or.inl ((Order.lt_succ_iff.mp l).antisymm bot_le)

theorem shift (δ β : O) : Final δ (2 + β) = ℵ_ (δ + β) := by
  have le : (2 : O) ≤ 2 + β := le_self_add
  simp [Final,le.not_gt,Ordinal.add_sub_cancel]

theorem strict {δ : O} (hi : ℵ₁ < ℵ_ δ) : StrictMono (Final δ) := by
  intro α β lt
  unfold Final
  split
  · rename_i h
    split
    · exact aleph_lt_aleph.mpr lt
    have sm : ℵ_ α ≤ ℵ₁ := by
      rcases two h with rfl|rfl
      · rw [aleph_zero]; exact aleph0_lt_aleph_one.le
      exact le_rfl
    exact sm.trans_lt (hi.trans_le (aleph_le_aleph.mpr le_self_add))
  rename_i l
  have u := (not_lt.mp l).trans lt.le
  rw [ite_eq_right u.not_gt]
  apply aleph_lt_aleph.mpr
  apply add_lt_add_right
  by_contra! h
  have bad := add_le_add_right h (2 : O)
  rw [Ordinal.add_sub_cancel_of_le u,Ordinal.add_sub_cancel_of_le (not_lt.mp l)] at bad
  exact lt.not_ge bad

def Indexing (P : Type) [Preorder P] (F : O → K) : Prop :=
  StrictMono F ∧ F 0 = ℵ₀ ∧ ∀ ξ : O, (ℵ₀ : K).ord < ξ →
    (Initial P ξ ↔ ∃ α, (F α).ord = ξ)

theorem indexing [Nonempty P] (s : SecondUncountable P θ)
    (keep : ∀ ρ ≥ θ, Preserved P ρ) {δ : O} (e : ℵ_ δ = θ) :
    Indexing P (Final δ) := by
  have hi := s.larger.trans_eq e.symm
  refine ⟨strict hi,by simp [Final],?_⟩
  intro ξ l
  constructor
  · intro h
    have b := old h
    have p : Preserved P ξ.card := show Initial P ξ.card.ord by rw [b]; exact h
    have m : ℵ₁ ≤ ξ.card := aleph_one_le_iff.mpr (ord_lt_ord.mp (l.trans_eq b.symm))
    rcases m.eq_or_lt with k|k
    · exact ⟨1,by simp [Final,k,b]⟩
    have ge := le_of_not_gt (fun a => collapsed_between s k a p)
    obtain ⟨γ,g⟩ := mem_range_aleph_iff.mpr (aleph0_lt_aleph_one.le.trans m)
    have d : δ ≤ γ := aleph_le_aleph.mp (by rw [e,g]; exact ge)
    refine ⟨2 + (γ - δ),?_⟩
    rw [shift,Ordinal.add_sub_cancel_of_le d,g,b]
  rintro ⟨α,rfl⟩
  change Preserved P (Final δ α)
  by_cases a : α < 2
  · rcases two a with rfl|rfl
    · simp [Final] at l
    simpa [Final,one_lt_two] using s.first
  apply keep
  rw [Final,ite_eq_right a,← e]
  exact aleph_le_aleph.mpr le_self_add


theorem fixed {θ : K} (reg : θ.IsRegular) (lim : Order.IsSuccLimit θ)
    (hi : ℵ₀ < θ) : ℵ_ θ.ord = θ := by
  apply le_antisymm _ (le_aleph_ord _)
  obtain ⟨δ,e⟩ := mem_range_aleph_iff.mpr hi.le
  rw [← e,aleph_le_aleph,e]
  have l : Order.IsSuccLimit δ := by
    induction δ using Ordinal.limitRecOn with
    | zero =>
      rw [aleph_zero] at e
      exact (hi.ne e).elim
    | add_one d _ =>
      have u : ℵ_ d < θ := (Order.lt_succ _).trans_eq ((succ_aleph d).trans e)
      exact ((lim.succ_lt u).ne ((succ_aleph d).trans e)).elim
    | limit _ l _ => exact l
  by_contra! a
  have cf := reg.le_cof_ord
  nth_rw 2 [← e] at cf
  rw [ord_aleph,cof_omega l] at cf
  exact (lt_ord.mp a).not_ge (cf.trans (Ordinal.cof_le_card _))

theorem at_position [Nonempty P] (s : SecondUncountable P θ)
    (keep : ∀ ρ ≥ θ, Preserved P ρ) (reg : θ.IsRegular) (lim : Order.IsSuccLimit θ) (β : O) :
    Indexing P (Final θ.ord) ∧ Final θ.ord (2 + β) = label θ β :=
  ⟨indexing s keep (fixed reg lim (aleph0_lt_aleph_one.trans s.larger)),shift _ _⟩

theorem eta_cases {η : O} (big : 2 ≤ η)
    (cf : (∃ ξ, η = ξ + 1) ∨ ℵ₀ < η.cof) :
    ∃ β, 2 + β = η ∧ (β = 0 ∨ (∃ γ, β = γ + 1) ∨
      (Order.IsSuccLimit β ∧ ℵ₀ < β.cof)) := by
  obtain ⟨β,rfl⟩ := position big
  refine ⟨β,rfl,?_⟩
  induction β using Ordinal.limitRecOn with
  | zero => exact .inl rfl
  | add_one γ _ => exact .inr (.inl ⟨γ,rfl⟩)
  | limit β lim _ =>
    refine .inr (.inr ⟨lim,?_⟩)
    rcases cf with ⟨ξ,e⟩|c
    · have b : Order.IsSuccLimit (2 + β) := isSuccLimit_add_iff.mpr (.inl lim)
      rw [e,← Order.succ_eq_add_one] at b
      exact ((b.succ_lt (Order.lt_succ ξ)).false).elim
    rwa [Ordinal.cof_add _ lim.pos.ne'] at c

end
end Neutral.Target
