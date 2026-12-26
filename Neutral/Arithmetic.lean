import Moore.IterationCardinals
/-! Countable exponent bounds without regularity at the target. The proof
of boundedness generalizes the regular calculation in Moore.CommonCardinal. -/
namespace Neutral.Target
open Cardinal Ordinal
open Continuum (Index)
noncomputable section
abbrev K := Cardinal.{0}
abbrev O := Ordinal.{0}
variable {θ κ ρ : K}
theorem bounded (inf : ℵ₀ ≤ κ) (sm : ρ < κ.ord.cof)
    (local_bound : ∀ d < κ, d ^ ρ ≤ κ) : κ ^ ρ ≤ κ := by
  let X := Σ i : Index κ, Index ρ → Set.Iio i
  let f (x : X) (a : Index ρ) := (x.2 a).val
  have onto : Function.Surjective f := by
    intro g
    have nco : ¬IsCofinal (Set.range g) := by
      intro co
      have e := Order.cof_le co
      rw [Ordinal.cof_toType] at e
      exact sm.not_ge (e.trans (mk_range_le.trans_eq (mk_ord_toType _)))
    unfold IsCofinal at nco
    push Not at nco
    obtain ⟨i,h⟩ := nco
    exact ⟨⟨i,fun j => ⟨g j,h _ (Set.mem_range_self _)⟩⟩,rfl⟩
  have small (i : Index κ) : #(Index ρ → Set.Iio i) ≤ κ := by
    rw [mk_arrow,mk_ord_toType,Cardinal.lift_id,Cardinal.lift_id]
    exact local_bound _ (Index.small i)
  have bound := mk_le_of_surjective onto
  rw [mk_arrow,mk_ord_toType,mk_ord_toType,Cardinal.lift_id,Cardinal.lift_id] at bound
  apply bound.trans
  unfold X
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => κ) small).trans
  rw [sum_const,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType,mul_eq_self inf]


def Segment (θ κ : K) : Prop :=
  ∀ d, θ ≤ d → d < κ → (2 : K) ^ d = Order.succ d

theorem from_segment (inf : ℵ₀ ≤ θ) (lt : θ < κ) (cf : ℵ₀ < κ.ord.cof)
    (gch : Segment θ κ) : κ ^ ℵ₀ = κ := by
  refine le_antisymm (bounded (inf.trans lt.le) cf ?_) (self_le_power _ one_lt_aleph0.le)
  intro d hd
  let m := max θ d
  have l : m < κ := max_lt lt hd
  have hi : ℵ₀ ≤ m := inf.trans (le_max_left ..)
  apply (power_le_power_right ((le_max_right θ d).trans (cantor _).le)).trans
  apply (power_le_power_left (cantor m).ne_zero hi).trans
  rw [← power_mul,mul_eq_self hi,gch _ (le_max_left ..) l]
  exact Order.succ_le_of_lt l

theorem gch (h : Segment ℵ₀ κ) (cf : ℵ₀ < κ.ord.cof) : κ ^ ℵ₀ = κ := by
  have lt : ℵ₀ < κ := cf.trans_le (by simpa using Ordinal.cof_le_card κ.ord)
  exact from_segment le_rfl lt cf h

theorem impossible (inf : ℵ₀ ≤ κ) (cf : κ.ord.cof ≤ ℵ₀) : κ < κ ^ ℵ₀ :=
  (lt_power_cof_ord inf).trans_le (power_le_power_left (aleph0_pos.trans_le inf).ne' cf)

theorem not_countable_cof : ℵ₀ < Cardinal.continuum.{0}.ord.cof :=
  lt_cof_ord_power le_rfl one_lt_two

theorem singular_gap (inf : ℵ₀ ≤ κ) (cf : κ.ord.cof = ℵ₁) :
    κ < κ ^ ℵ₁ := cf ▸ lt_power_cof_ord inf

def label (θ : K) (β : O) : K := ℵ_ (θ.ord + β)
theorem label_zero (h : θ.IsInaccessible) : label θ 0 = θ := by
  simp [label,h.aleph_ord]
theorem label_succ (θ : K) (β : O) : label θ (β+1) = Order.succ (label θ β) := by
  rw [label,label,succ_aleph,add_assoc]
theorem label_lt (h : θ.IsInaccessible) {β : O} (p : 0 < β) : θ < label θ β := by
  calc
    θ = label θ 0 := (label_zero h).symm
    _ < label θ β := aleph_lt_aleph.mpr (add_lt_add_right p _)

theorem label_limit (θ : K) {β : O} (h : Order.IsSuccLimit β) :
    (label θ β).ord.cof = β.cof := by
  rw [label,ord_aleph,cof_omega (isSuccLimit_add_iff.mpr (.inl h)),cof_add _ h.pos.ne']

theorem label_mu (θ : K) : (label θ ω₁).ord.cof = ℵ₁ := by
  rw [label_limit _ (Cardinal.isSuccLimit_omega _),cof_omega_one]

theorem position {η : O} (h : 2 ≤ η) : ∃ β, 2 + β = η :=
  ⟨η - 2,Ordinal.add_sub_cancel_of_le h⟩

theorem label_power (h : θ.IsInaccessible) (β : O) (g : Segment θ (label θ β))
    (good : β = 0 ∨ (∃ γ, β = γ + 1) ∨ (Order.IsSuccLimit β ∧ ℵ₀ < β.cof)) :
    label θ β ^ ℵ₀ = label θ β := by
  rcases good with rfl|⟨γ,rfl⟩|⟨lim,cf⟩
  · rw [label_zero h]
    refine le_antisymm (bounded h.aleph0_lt.le (h.aleph0_lt.trans_le h.isRegular.le_cof_ord) ?_)
      (self_le_power _ one_lt_aleph0.le)
    intro d hd
    apply (power_le_power_right (cantor d).le).trans
    rw [← power_mul]
    exact (h.isStrongPrelimit (mul_lt_of_lt h.aleph0_lt.le hd h.aleph0_lt)).le
  · have l := label_lt h (show 0 < γ + 1 by exact lt_of_le_of_lt bot_le (Order.lt_succ γ))
    apply from_segment h.aleph0_lt.le l _ g
    rw [label,←add_assoc,ord_aleph,Cardinal.cof_omega_add_one]
    exact h.aleph0_lt.trans (by simpa [label,add_assoc] using l)
  · apply from_segment h.aleph0_lt.le (label_lt h lim.pos) _ g
    rwa [label_limit _ lim]

end
end Neutral.Target
