import Neutral.LongAnswer
/-! A claim answered on strict names is true in the actual
Boolean H of the collapse extension. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

open Ordinal
abbrev tuple {a : Logic.Claim} (x : Question θ a P) := fun i => (x i).val.name
variable [Preorder P] [Nonempty P] {a : Logic.Claim}

theorem claim (h : θ.IsInaccessible) (o : CHDom.Frame P θ)
    (works : ∀ x : Question θ a P, ∃ p, (∀ q, q ≤ p) ∧ Answer o.second.larger a p (tuple x)) :
    Boolean.Forces P a := by
  apply (CHDom.force_iff o).mpr
  intro u q m
  let D (t : RawTree θ P) := t.val.name.interpretation
  have e : ∀ i, (u i ∈ᴮ family D).atCond q :=
    fun i => (family_mem ..).mpr (local_tree h o (m i))
  obtain ⟨r,k,x,v⟩ := PhiTree.Boolean.local_tuple D u e
  obtain ⟨p,g,a⟩ := works x
  obtain ⟨s,l,w,n,d⟩ := a r
  refine ⟨s,l.trans k,interpretation ∘ w,fun i => (n i).inside h o.second _,?_⟩
  apply truth_subst _ ((check_value ..).mpr d)
  rintro (_|(_|i))
  · change ((ordName o.second.larger p ω₁ le_rfl).interpretation =ᴮ
      ground P ω₁).atCond s
    rw [ord_eq _ g]
    exact eq_refl _ _
  · exact eq_flip (Value.down _ l (v _))
  · exact eq_refl _ _
end
end Neutral.Long
