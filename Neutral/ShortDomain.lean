import Neutral.Narrow
/-! Strict-size versions of Continuum.NameTrees.represent and
Continuum.BooleanDomain.subtree. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

abbrev RawTree (θ : K) (P : Type) := {t : SmallName.Tree θ P // Narrow t.name}
abbrev Question (θ : K) (b : Logic.Claim) (P : Type) := Option b.U → RawTree θ P

variable [Preorder P]
theorem form (x : SmallName θ P) (n : Narrow x) :
    ∃ t : Tree θ P, Narrow t.name ∧ ∀ p, same x t.name p := by
  induction x with
  | node I h a x ih =>
    obtain ⟨f⟩ : Nonempty (I ↪ Index θ) := (le_def _ _).mp (h.trans_eq (mk_ord_toType _).symm)
    let e := Equiv.ofInjective f f.injective
    rw [Narrow] at n
    choose t nt ht using fun i => ih i (n.2 i)
    refine ⟨.node (Set.range f) (a ∘ e.symm) (t ∘ e.symm),?_,fun p => ?_⟩
    · rw [Tree.name,Narrow]
      exact ⟨mk_range_le.trans_lt n.1,fun i => nt _⟩
    rw [Tree.name,same]
    constructor
    · intro i q _ l r rq
      refine ⟨r,le_rfl,e i,?_⟩
      simp only [Function.comp_apply,e.symm_apply_apply]
      exact ⟨rq.trans l,ht _ _⟩
    · intro j q _ l r rq
      exact ⟨r,le_rfl,e.symm j,rq.trans l,ht _ _⟩


variable [Nonempty P]
theorem Narrow.subtree (hθ : θ.IsInaccessible) (a : SmallName θ P) (na : Narrow a) :
    ∃ (I : Type), #I < θ ∧ ∃ g : I → Obj P, ClosedFamily g ∧ ∃ j, g j = a.interpretation := by
  induction a with
  | node D h b x ih =>
    rw [Narrow] at na
    choose I sz g sub top eq using fun i => ih i (na.2 i)
    let B := Unit ⊕ (Σ i, I i)
    let f : B → Obj P := Sum.elim (fun _ => (node D h b x).interpretation)
      (fun t => g t.1 t.2)
    have bound : #(Σ i, I i) < θ := by
      rw [mk_sigma]
      exact sum_lt_of_isRegular hθ.isRegular na.1 sz
    refine ⟨B,?_,f,?_,.inl (),rfl⟩
    · rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
      exact add_lt_of_lt hθ.aleph0_lt.le (mk_le_aleph0.trans_lt hθ.aleph0_lt) bound
    · rintro (_|⟨i,k⟩) j
      · change D at j
        exact ⟨.inr ⟨j,top j⟩,eq j⟩
      · obtain ⟨l,hl⟩ := sub i k j
        exact ⟨.inr ⟨i,l⟩,hl⟩


theorem Narrow.inside (h : θ.IsInaccessible) (c : Iteration.SecondUncountable P θ)
    {x : SmallName θ P} (n : Narrow x) (p : P) :
    (PsiBool.inside x.interpretation).atCond p := by
  obtain ⟨I,l,g,t,i,e⟩ := Narrow.subtree h x n
  exact PsiBool.inside_of_packed c (κ := max ℵ₀ #I) le_sup_left (max_lt h.aleph0_lt l)
    ⟨I,le_sup_right,g,t,i,e⟩ p

theorem local_tree (h : θ.IsInaccessible) (o : CHDom.Frame P θ)
    {x : Obj P} {p : P} (m : (PsiBool.inside x).atCond p) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ t : RawTree θ P, (x =ᴮ t.val.name.interpretation).atCond r := by
  intro q k
  obtain ⟨a,l,z,f,g,t,c⟩ := (Internal.small_iff x ℵ₁ p).mp m q k
  obtain ⟨s,u,y,n,e⟩ := compress h.isRegular o.second.larger o.chain x t c _ le_rfl g
  obtain ⟨w,nw,b⟩ := form y n
  exact ⟨s,u.trans l,⟨w,nw⟩,eq_trans e ((same_value ..).mpr (b s))⟩

end
end Neutral.Long
