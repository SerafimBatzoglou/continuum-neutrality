import Neutral.CopyEntries
/-! The same Boolean formulas compute the residual cost matrix
before and after the extension. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber Moore.PhiTree Moore.Branches
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {T : Input (Condition μ)} {L : Listing (Condition μ)}

def keep {P : Type} [Preorder P] (S : Input P) (W : Listing P) (x : Node) :=
  placed S x ⊓ (⨆ i : Iio x.1, closeList W i.val x)ᶜ

theorem survives {P : Type} [Preorder P] {S : Input P} {W : Listing P}
    {p : P} {x : Node} (e : Entries S W) :
    (keep S W x).atCond p ↔ Survives S W p x := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro i l q k t
    apply b q k
    apply (Value.some_at ..).mpr
    intro r u
    exact ⟨r,le_rfl,⟨i,l⟩,fun z m => ⟨z,le_rfl,e.down (m.trans u) t⟩⟩
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  intro q l u
  obtain ⟨r,k,i,h⟩ := (Value.some_at ..).mp u q le_rfl
  obtain ⟨s,t,f⟩ := h r le_rfl
  exact b _ i.property s (t.trans (k.trans l)) f

omit [IsProbabilityMeasure μ] in
theorem link_eq (h : TreeLaw T) (e : Entries T L) (x y) :
    link (residual h L) x y = (keep T L x ⊓ keep T L y) ⊓ edgeVal T x y := by
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q k
    obtain ⟨r,l,u⟩ := m q k
    exact ⟨r,l,⟨(survives e).mpr u.low,(survives e).mpr u.high⟩,u.le⟩
  rintro ⟨⟨u,v⟩,t⟩ q l
  exact ⟨q,le_rfl,Edge.down (T := residual h L)
    ⟨(survives e).mp u,(survives e).mp v,t⟩ l⟩

namespace Embeds
variable (F : Embeds μ ν)

omit [IsProbabilityMeasure ν] in
theorem copy_keep (T : Input (Condition μ)) (L : Listing (Condition μ)) (x) :
    keep (F.table T) (F.copy L) x = F.send (keep T L x) := by
  simp only [keep,placed,copy,recover,table,Function.comp_apply,F.inf,F.compl,F.join]

theorem same_cost (h : TreeLaw T) (e : Entries T L) :
    cost (residual ((F.tree T).mpr h) (F.copy L)) = cost (residual h L) := by
  have same (x y) : ν.real (area (residual ((F.tree T).mpr h) (F.copy L)) x y) =
      μ.real (area (residual h L) x y) := by
    have eq : F.send (link (residual h L) x y) =
        link (residual ((F.tree T).mpr h) (F.copy L)) x y := by
      rw [link_eq h e,link_eq _ (F.entries e),F.inf,F.inf,F.copy_keep,F.copy_keep]
      rfl
    exact (F.mass (area_rep _ x y) (eq.symm ▸ area_rep _ x y)).symm
  funext x y
  simp only [cost,same]

end Embeds
end
end Neutral.Random
