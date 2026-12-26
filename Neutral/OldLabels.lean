import Neutral.TailEffect
/-! Later levels cannot have a smaller ordinal label. This applies
even if no uniform bound on the length of the iteration was fixed
at an earlier cardinal. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

variable {P : Type} [Preorder P] [Nonempty P]

theorem bound (F : O → O) (inc : StrictMono F) (inf : ∀ i, (ℵ₀ : K).ord ≤ F i)
    (surv : ∀ i, Target.Initial P (F i)) (α : O) :
    (ℵ_ α : K).ord ≤ F α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have e := Target.old (surv α)
    obtain ⟨β,k⟩ := mem_range_aleph_iff.mpr (ord_le_ord.mp ((inf α).trans_eq e.symm))
    have l := (congrArg Cardinal.ord k).trans e
    by_contra! low
    have b : β < α := aleph_lt_aleph.mp (ord_lt_ord.mp (l.trans_lt low))
    exact (inc b).not_ge (l.ge.trans (ih _ b))

theorem later {i j : O} (ij : i ≤ j)
    (F : O → O) (inc : StrictMono F) (inf : ∀ i, (ℵ₀ : K).ord ≤ F i)
    (surv : ∀ i, Target.Initial P (F i)) :
    (next (Target.label θ i)).ord ≤ F (θ.ord + j + 1) := by
  apply le_trans _ (bound F inc inf surv _)
  rw [next,Target.label,succ_aleph]
  exact ord_le_ord.mpr (aleph_le_aleph.mpr (add_le_add_left (add_le_add_right ij _) _))

omit [Nonempty P] in
theorem cofinality (h : Old P ρ) (l : ℵ₀ < ρ) {β : O} (c : ℵ₀ < β.cof) :
    ∀ (f : ℕ → β.ToType → Value P) p, (∀ n, (⨆ y, f n y).atCond p) →
      (∀ q ≤ p, ∀ n x y, (f n x).atCond q → (f n y).atCond q → x = y) →
      ¬ ∀ x, ∀ q ≤ p, ∃ r ≤ q, ∃ n y, x ≤ y ∧ (f n y).atCond r := by
  intro f p t u a
  obtain ⟨q,d,g,b⟩ := h _ (mk_nat.trans_lt l) _ f p t
  have big : IsCofinal (range g) := by
    intro x
    obtain ⟨r,k,n,y,z,v⟩ := a x q d
    exact ⟨g n,mem_range_self _,z.trans_eq (u _ (k.trans d) n y _ v (Value.down _ k (b n)))⟩
  apply c.not_ge
  rw [← Ordinal.cof_toType]
  exact (Order.cof_le big).trans (mk_range_le.trans_eq mk_nat)

end
end Neutral.Adjust
