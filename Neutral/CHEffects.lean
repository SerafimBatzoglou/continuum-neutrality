import Neutral.GenericWord
/-! Effects of a totally proper, ω₂-cc iteration over a CH model.
A single condition decides all bits of an arbitrary name for a real. -/
namespace Neutral.CH
open Moore Moore.Iteration ListStep.Prefix Continuum Cardinal Ordinal Set
open Continuum.Value (some_at)
noncomputable section
variable {P : Type} [Preorder P]

abbrev two := (ℵ_ 2 : Cardinal.{0})
theorem succ : Order.succ (ℵ₁ : Cardinal.{0}) = two := by
  simpa only [one_add_one_eq_two] using succ_aleph (1 : Ordinal.{0})
theorem hi : ℵ₁ < two := (Order.lt_succ _).trans_eq succ
theorem reg : two.IsRegular := succ ▸ isRegular_succ aleph0_lt_aleph_one.le

theorem traces (t : Total P) : Local.Traces P := by
  intro J hj D d p
  obtain ⟨q,k,u⟩ := together t D d p
  choose f hf le using u
  exact ⟨q,k,range f,countable_range f,fun j r l =>
    ⟨_,mem_range_self j,hf j,r,le_rfl,l.trans (le j)⟩⟩

theorem no_reals (t : Total P) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Preparation.Enumerates P ℵ₀ ℵ₁ := by
  have e : #(Index ℵ₁) = #(Set (Index ℵ₀)) := by
    rw [mk_set,mk_ord_toType,mk_ord_toType]
    exact ch.symm
  obtain ⟨f⟩ := Cardinal.eq.mp e
  have : Countable (Index ℵ₀) := mk_le_aleph0_iff.mp (mk_ord_toType _).le
  refine ⟨fun j k => Value.const _ (k ∈ f j),fun X p => ?_⟩
  let D := fun i => {q | (X i).atCond q ∨ (X i)ᶜ.atCond q}
  have d (i) : Dense (D i) := (X i).casesAt
  obtain ⟨q,k,g⟩ := together t D d p
  let S := {i | (X i).atCond q}
  refine ⟨q,k,f.symm S,fun i r l => ?_⟩
  change i ∈ f (f.symm S) ↔ _
  rw [f.apply_symm_apply]
  refine ⟨fun m => Value.down _ l m,fun m => ?_⟩
  obtain ⟨z,h|h,y⟩ := g i
  · exact Value.down _ y h
  exact (h r (l.trans y) m).elim

theorem cofinal (t : Total P) (c : ChainCondition two P) {κ : Cardinal.{0}} (i : ℵ₀ ≤ κ)
    (cf : ℵ₀ < κ.ord.cof) : Target.CofIn P κ κ.ord.cof := by
  refine ⟨?_,Target.upper _ _⟩
  rcases (aleph_one_le_iff.mpr cf).eq_or_lt with e|l
  · rw [← e]
    exact Target.trace_lower (traces t) cf
  exact Target.cc_lower i c (succ ▸ Order.succ_le_of_lt l)

theorem frame (t : Total P) (cc : ChainCondition two P) : CHDom.Frame P two := by
  have a : StationaryName.RegularIn ℵ₁ P := by
    intro α l p f tot one co
    have cf := aleph0_lt_aleph_one.trans_eq (isRegular_aleph_one.cof_ord.symm)
    apply Target.trace_lower (traces t) cf α l f p ⟨tot,one⟩
    intro x q k
    obtain ⟨r,m,i,g⟩ := (some_at ..).mp (co x) q k
    obtain ⟨s,v,y,b⟩ := (some_at ..).mp g r le_rfl
    exact ⟨s,v.trans m,i,y.val,y.property,b⟩
  have b := reg_of_cc reg (aleph0_lt_aleph_one.trans hi) le_rfl cc
  refine ⟨cc,hi,preserved_of_regular a,a,preserved_of_regular b,b,?_⟩
  intro β pos lt
  have : Nonempty β.ToType := ⟨ToType.mk ⟨0,pos⟩⟩
  have low : #β.ToType ≤ #(Index ℵ₁) := by
    rw [mk_toType,show #(Index ℵ₁) = ℵ₁ from mk_ord_toType _,← Order.lt_succ_iff,succ]
    exact lt_ord.mp lt
  have id : Surjects P β.ToType β.ToType := by
    refine ⟨fun i j => Value.const P (i = j),fun _ => ⟨?_,?_,?_⟩⟩
    · exact fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,i,rfl⟩
    · exact fun _ _ _ h k => Eq.trans (Eq.symm h) k
    · exact fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,i,rfl⟩
  exact id.reindex low

theorem effects [Nonempty P] (t : TotalProper P) (cc : ChainCondition two P)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    CHDom.Frame P two ∧ Preparation.Uncollapsed P ∧
      (∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → Target.CofIn P ρ ρ.ord.cof) ∧
      PhiTree.Boolean.continuumEq P ℵ₁ = ⊤ := by
  have o := frame t.total cc
  refine ⟨o,?_,fun _ => cofinal t.total cc,Common.ch_value (no_reals t.total ch)⟩
  intro κ inf
  rcases (aleph_one_le_iff.mpr inf).eq_or_lt with rfl|l
  · exact o.second.first
  exact preserved_above reg (aleph0_lt_aleph_one.trans hi) cc (succ ▸ Order.succ_le_of_lt l)

end
end Neutral.CH
