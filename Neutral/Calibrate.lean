import Neutral.FixedPair
/-! The two preparations have different outputs. In the common
ground we calculate which ground label belongs to each position, and
verify the inputs supplied by each preparation at every high label. -/
namespace Neutral.Target
open Moore Moore.Iteration Continuum Cardinal Ordinal
noncomputable section
variable {θ κ : K}

structure Start (θ κ : K) : Prop where
  first : ∀ (P : Type) [Preorder P] [Nonempty P], PhiTree.Proper P → #P ≤ θ →
    ChainCondition θ P → SecondUncountable P θ → Effects P θ ∧ OmegaList P κ
  second : ∃ _ : Nonempty (Ground.Add.Poset κ), Ready (Ground.Add.Poset κ) θ κ ∧
    ∀ ρ : K, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → CofIn (Ground.Add.Poset κ) ρ ρ.ord.cof

theorem start (h : θ.IsInaccessible) (ch : (𝔠 : K) = ℵ₁)
    (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ) : Start θ κ :=
  let v := arithmetic h ch lt pow
  ⟨v.1,v.2⟩

theorem gchStart (h : θ.IsInaccessible) (g : Preparation.GCH)
    (lt : θ < κ) (cf : ℵ₀ < κ.ord.cof) : Start θ κ :=
  start h (Common.ch g) lt (common_power g cf)

/-- At ground cofinality ω₁, the countable power suffices even though
the ω₁ power is provably too large. -/
theorem critical (h : θ.IsInaccessible) (g : Preparation.GCH)
    (lt : θ < κ) (cf : κ.ord.cof = ℵ₁) :
    Start θ κ ∧ finalCof θ κ = ℵ₁ ∧ κ ^ ℵ₀ = κ ∧ κ < κ ^ ℵ₁ := by
  have k := aleph0_lt_aleph_one.trans_eq cf.symm
  exact ⟨gchStart h g lt k,mu_fixed (Ground.Prepared.of_inaccessible h).large cf,
    gch (Common.gch_between g le_rfl) k,singular_gap (h.aleph0_lt.trans lt).le cf⟩

def Admissible (η : O) := 1 ≤ η ∧ ((∃ ξ, η = ξ + 1) ∨ ℵ₀ < η.cof)

theorem necessary {η : O} (e : (𝔠 : K) = ℵ_ η) : Admissible η := by
  have cf := not_countable_cof
  rw [e,ord_aleph] at cf
  have a : 1 ≤ η := aleph_le_aleph.mp (aleph_one_le_continuum.trans_eq e)
  refine ⟨a,?_⟩
  induction η using Ordinal.limitRecOn with
  | zero => exact (not_le.mpr one_pos a).elim
  | add_one γ _ => exact .inl ⟨γ,rfl⟩
  | limit β lim _ => exact .inr (by rwa [cof_omega lim] at cf)

theorem position_choices (h : θ.IsInaccessible) (g : Preparation.GCH) (η : O)
    (d : Admissible η) :
    (η = 1 ∧ Final θ.ord η = ℵ₁) ∨ (η = 2 ∧ Final θ.ord η = θ) ∨
    ∃ β, 0 < β ∧ 2 + β = η ∧ Final θ.ord η = label θ β ∧
      θ < label θ β ∧ Start θ (label θ β) := by
  rcases d.1.eq_or_lt with e|l
  · subst η
    exact .inl ⟨rfl,by simp [Final]⟩
  have y : 2 ≤ η := by simpa only [Order.succ_eq_add_one,one_add_one_eq_two] using Order.succ_le_of_lt l
  obtain ⟨β,rfl,z,_,k⟩ := high_labels h g η y d.2
  rcases eq_or_ne β 0 with rfl|n
  · right; left
    rw [add_zero] at z ⊢
    exact ⟨rfl,z.trans (label_zero h)⟩
  have p : 0 < β := pos_iff_ne_zero.mpr n
  have t := label_lt h p
  exact .inr (.inr ⟨β,p,rfl,z,t,start h (Common.ch g) t k.le⟩)


/-- The same sentence constructors precede every target quantifier.
The starting-model assumptions of the component implications remain
separate, as in Moore.Answer.verified_pair. -/
theorem calibrated {a b : Logic.Claim} (m : ALM.Inputs a b) :
    ∃ P Q : Logic.Claim, FixedPair a b P Q ∧
      (PhiTree.PFA → P.TrueIn ∧ Q.TrueIn ∧ (𝔠 : K) = ℵ_ 2) ∧
      (∀ {T : CH.Tests}, CH.Rules b T → (𝔠 : K) = ℵ₁ → a.TrueIn →
        let _ := (CH.iterate b T).last
        P.TrueIn ∧ Stable CH.Whole ∧ Realizes CH.Whole Q ℵ₁) ∧
      (∀ θ : K, θ.IsInaccessible → Preparation.GCH → ∀ κ > θ,
        ℵ₀ < κ.ord.cof → Start θ κ) ∧
      (∀ θ : K, θ.IsInaccessible → Preparation.GCH → ∀ η, Admissible η →
        Final θ.ord η = ℵ₁ ∨ Final θ.ord η = θ ∨
          θ < Final θ.ord η ∧ Start θ (Final θ.ord η)) := by
  refine ⟨Logic.first a,Logic.second b,Neutral.fixed m,?_,?_,?_,?_⟩
  · intro pfa
    obtain ⟨p,q⟩ := (Neutral.fixed m).joint pfa
    exact ⟨p,q,(Neutral.fixed m).exactSize p q⟩
  · exact fun r ch u => afterA m r ch u
  · exact fun _ h g _ => gchStart h g
  intro θ h g η d
  rcases position_choices h g η d with ⟨_,e⟩|⟨_,e⟩|⟨β,_,_,e,l,v⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (e.symm ▸ And.intro l v))

end
end Neutral.Target
