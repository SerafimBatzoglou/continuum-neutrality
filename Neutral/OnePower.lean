import Neutral.Freeze
/-! A one-stage adjustment at any infinite cardinal. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

abbrev next (κ : K) := Order.succ κ
abbrev Stage (κ : K) := MapTo (next κ) (Set (Index κ))

theorem height (k : ℵ₀ ≤ κ) : RegularHeight (next κ) :=
  ⟨isRegular_succ k,k.trans_lt (Order.lt_succ _)⟩

instance (κ : K) : Nonempty (Stage κ) :=
  ⟨⟨∅,by simp [next],by simp⟩⟩

structure Step (P : Type) [Preorder P] (κ : K) : Prop where
  closed : ShortClosed (next κ) P
  short : Old P (next κ)
  subset : Decides P (next κ)
  keep : ∀ μ ≤ next κ, Preserved P μ
  raises : Enumerates P κ (next κ)

theorem adjustment (k : ℵ₀ ≤ κ) : Step (Stage κ) κ := by
  have h := height k
  have c : ShortClosed (next κ) (Stage κ) := MapTo.closed h
  have z := old h c
  have u := decides h c
  exact ⟨c,z,u,fun _ => kept z,enumerates (Order.lt_succ _) u (MapTo.onto h)⟩

abbrev Begin := Stage ℵ₀
theorem beginSize (h : θ.IsInaccessible) : #Begin < θ := by
  have r : Long.Weak.Room θ := ⟨(Iteration.Ground.Prepared.of_inaccessible h).large,h.isStrongPrelimit⟩
  exact MapTo.small_poset r (r.next h.aleph0_lt) (r.sets ((mk_ord_toType _).trans_lt h.aleph0_lt))

theorem beginCH :
    ShortClosed ℵ₁ Begin ∧ Preserved Begin ℵ₁ ∧ Common.powerSetSize Begin ℵ₀ ℵ₁ = ⊤ := by
  have e : next ℵ₀ = (ℵ₁ : K) := by simp [next]
  have s := adjustment (κ := ℵ₀) le_rfl
  refine ⟨e ▸ s.closed,s.keep _ e.ge,Common.ch_value ?_⟩
  exact e ▸ s.raises

theorem retains (h : θ.IsInaccessible) :
    Long.Weak.Stays Begin θ ∧ StationaryName.RegularIn θ Begin ∧
    (∀ κ : K, θ ≤ κ → κ ^ ℵ₀ ≤ κ → Target.OmegaList Begin κ) ∧
    (∀ κ : K, θ ≤ κ.ord.cof → Target.CofIn Begin κ κ.ord.cof) := by
  have s := beginSize h
  have r : Long.Weak.Room θ := ⟨(Iteration.Ground.Prepared.of_inaccessible h).large,h.isStrongPrelimit⟩
  have cc := Long.Weak.small_chain s
  exact ⟨r.stays s,Iteration.reg_of_cc h.isRegular h.aleph0_lt le_rfl cc,
    fun _ l p => Target.omegaList (Target.closed_traces beginCH.1)
      (h.aleph0_lt.le.trans l) p (s.le.trans l),
    fun κ l => ⟨Target.cc_lower (h.aleph0_lt.le.trans (l.trans (by
      simpa using Ordinal.cof_le_card κ.ord))) cc l,Target.upper _ _⟩⟩

theorem source {M : K → Prop} (s : Long.Source θ M) :
    Long.Source θ (fun ρ => M ρ ∧ #Begin < ρ) := by
  refine ⟨s.inaccessible,fun _ m => s.large _ m.1,?_⟩
  intro k l
  obtain ⟨ρ,d,g,u⟩ := s.many _ (max_lt l (beginSize s.inaccessible))
  exact ⟨ρ,d,(max_lt_iff.mp g).1,u,(max_lt_iff.mp g).2⟩

end
end Neutral.Adjust
