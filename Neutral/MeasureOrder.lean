import Neutral.RandomRead
import Continuum.Boolean
import Continuum.NiceNames
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
/-! Positive measurable sets ordered by inclusion. Their regular opens
are exactly the measurable events modulo almost-everywhere equality. -/
namespace Neutral.Random
open Continuum MeasureTheory Set Filter
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Condition (μ : Measure Ω) where
  val : Set Ω
  meas : MeasurableSet val
  pos : μ val ≠ 0

instance : Preorder (Condition μ) := Preorder.lift Condition.val
abbrev B (μ : Measure Ω) := Value (Condition μ)
namespace Condition

theorem no_null (p : Condition μ) (e : ∀ᵐ x ∂μ, x ∉ p.val) : False :=
  p.pos (by simpa using ae_iff.mp e)

theorem overlap (p : Condition μ) {S : Set (Set Ω)} (c : S.Countable)
    (h : p.val ≤ᵐ[μ] ⋃₀ S) : ∃ s ∈ S, μ (p.val ∩ s) ≠ 0 := by
  by_contra! z
  have e : ∀ᵐ x ∂μ, ∀ s ∈ S, x ∉ p.val ∩ s := by
    apply (ae_ball_iff c).mpr
    exact fun s m => ae_iff.mpr (by simpa using z s m)
  apply p.no_null
  filter_upwards [h,e] with x hx v
  intro t
  obtain ⟨u,m,k⟩ := mem_sUnion.mp (hx t)
  exact v u m ⟨t,k⟩

theorem dense_family [SFinite μ] (T : Set (Condition μ)) :
    ∃ S ⊆ T, S.Countable ∧ ∀ p ∈ T, p.val ≤ᵐ[μ] ⋃ q ∈ S, q.val := by
  obtain ⟨D,sub,c,h⟩ := μ.exists_ae_subset_biUnion_countable
    (C := val '' T) (by rintro _ ⟨p,_,rfl⟩; exact p.meas)
  choose q hq e using fun s : D => sub s.property
  have : Countable D := c.to_subtype
  refine ⟨range q,range_subset_iff.mpr hq,countable_range q,?_⟩
  intro p t
  filter_upwards [h _ ⟨p,t,rfl⟩] with x hx
  intro v
  obtain ⟨s,m,l⟩ := mem_sUnion.mp (hx v)
  exact mem_iUnion₂.mpr ⟨q ⟨s,m⟩,mem_range_self _,by rwa [e]⟩

theorem meet_family {S : Set (Condition μ)} (c : S.Countable)
    (p : Condition μ) (v : p.val ≤ᵐ[μ] ⋃ q ∈ S, q.val) :
    ∃ q ∈ S, Compatible p q := by
  have e : (⋃ q ∈ S, q.val) = ⋃₀ (val '' S) := by ext; simp
  rw [e] at v
  obtain ⟨_,⟨q,m,rfl⟩,k⟩ := p.overlap (c.image _) v
  exact ⟨q,m,⟨p.val ∩ q.val,p.meas.inter q.meas,k⟩,inter_subset_left,inter_subset_right⟩

theorem ccc (μ : Measure Ω) [SFinite μ] : CCC (Condition μ) := by
  intro T t
  obtain ⟨S,l,c,h⟩ := dense_family T
  apply c.mono
  intro p v
  obtain ⟨q,u,b⟩ := meet_family c p (h p v)
  exact (show p = q from by_contra fun ne => t v (l u) ne b).symm ▸ u

end Condition

def Represents (v : B μ) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∀ p : Condition μ, v.atCond p ↔ p.val ≤ᵐ[μ] A

theorem realize [SFinite μ] (v : B μ) : ∃ A, Represents v A := by
  obtain ⟨S,l,c,h⟩ := Condition.dense_family {p | v.atCond p}
  refine ⟨⋃ q ∈ S, q.val,MeasurableSet.biUnion c (fun q _ => q.meas),?_⟩
  intro p
  refine ⟨h p,fun cov => v.regular ?_⟩
  intro q qp
  have e : q.val ≤ᵐ[μ] p.val := Eventually.of_forall fun _ t => (show q.val ⊆ p.val from qp) t
  obtain ⟨r,m,s,sq,sr⟩ := Condition.meet_family c q (e.trans cov)
  exact ⟨s,sq,v.down sr (l m)⟩

def event (μ : Measure Ω) (A : Set Ω) : B μ :=
  Value.close (fun p : Condition μ => p.val ⊆ A)

theorem event_rep (μ : Measure Ω) {A : Set Ω} (h : MeasurableSet A) :
    Represents (event μ A) A := by
  refine ⟨h,fun p => ⟨?_,?_⟩⟩
  · intro m
    rw [ae_subset]
    by_contra z
    let q : Condition μ := ⟨p.val \ A,p.meas.diff h,z⟩
    obtain ⟨r,rq,t⟩ := m q sdiff_subset
    exact r.no_null (Eventually.of_forall fun x hx =>
      ((show r.val ⊆ q.val from rq) hx).2 (t hx))
  · intro m q l
    have k : μ (q.val ∩ A) ≠ 0 := by
      intro z
      apply q.no_null
      have u : ∀ᵐ x ∂μ, x ∉ q.val ∩ A := ae_iff.mpr (by simpa using z)
      filter_upwards [m,u] with x a b
      exact fun hx => b ⟨hx,a ((show q.val ⊆ p.val from l) hx)⟩
    exact ⟨⟨q.val ∩ A,q.meas.inter h,k⟩,inter_subset_left,inter_subset_right⟩


namespace Represents
variable {A D : Set Ω} {v w : B μ}

theorem le (a : Represents v A) (b : Represents w D) :
    v ≤ w ↔ A ≤ᵐ[μ] D := by
  constructor
  · intro l
    rw [ae_subset]
    by_contra h
    let p : Condition μ := ⟨A \ D,a.1.diff b.1,h⟩
    have u := (b.2 p).mp (l p ((a.2 p).mpr (Eventually.of_forall fun _ m => m.1)))
    exact p.no_null (u.mono fun _ hx t => t.2 (hx t))
  · exact fun l p h => (b.2 p).mpr (((a.2 p).mp h).trans l)

theorem eq (a : Represents v A) (b : Represents w D) : v = w ↔ A =ᵐ[μ] D := by
  rw [le_antisymm_iff,a.le b,b.le a]
  exact ⟨fun ⟨l,h⟩ => l.antisymm h,fun e => ⟨Filter.Eventually.mono e fun _ h => h.mp,Filter.Eventually.mono e fun _ h => h.mpr⟩⟩

theorem change (a : Represents v A) (e : A =ᵐ[μ] D) (d : MeasurableSet D) :
    Represents v D := by
  obtain rfl := (a.eq (event_rep μ d)).mpr e
  exact event_rep μ d

theorem constant (μ : Measure Ω) (P : Prop) :
    Represents (Value.const (Condition μ) P) { _x | P } := by
  by_cases h : P
  · refine ⟨by simp [h],fun p => ⟨fun _ => Eventually.of_forall fun _ _ => h,fun _ => h⟩⟩
  · refine ⟨by simp [h],fun p => ⟨fun e => (h e).elim,?_⟩⟩
    exact fun e => (p.no_null (e.mono fun _ u v => h (u v))).elim

theorem top (μ : Measure Ω) : Represents (⊤ : B μ) univ := constant μ True
theorem bot (μ : Measure Ω) : Represents (⊥ : B μ) ∅ := constant μ False

theorem full (a : Represents v A) : v = ⊤ ↔ ∀ᵐ x ∂μ, x ∈ A := by
  rw [← top_le_iff,(top μ).le a]
  exact ⟨fun h => h.mono fun _ t => t (mem_univ _),fun h => h.mono fun _ t _ => t⟩

theorem inf (a : Represents v A) (b : Represents w D) : Represents (v ⊓ w) (A ∩ D) := by
  refine ⟨a.1.inter b.1,fun p => ?_⟩
  change v.atCond p ∧ w.atCond p ↔ _
  rw [a.2,b.2]
  exact ⟨fun h => (h.1.and h.2).mono fun _ x p => ⟨x.1 p,x.2 p⟩,
    fun h => ⟨h.mono fun _ x p => (x p).1,h.mono fun _ x p => (x p).2⟩⟩

theorem compl (a : Represents v A) : Represents (vᶜ) (Aᶜ) := by
  refine ⟨a.1.compl,fun p => ⟨?_,?_⟩⟩
  · intro n
    rw [ae_subset,sdiff_compl]
    by_contra h
    let q : Condition μ := ⟨p.val ∩ A,p.meas.inter a.1,h⟩
    exact n q inter_subset_left ((a.2 q).mpr (Eventually.of_forall fun _ m => m.2))
  · intro hp q l w
    apply q.no_null
    filter_upwards [hp,(a.2 q).mp w] with x h e
    exact fun u => h ((show q.val ⊆ p.val from l) u) (e u)

theorem all {I : Type*} [Countable I] {E : I → Set Ω} {V : I → B μ}
    (a : ∀ i, Represents (V i) (E i)) : Represents (⨅ i, V i) (⋂ i, E i) := by
  refine ⟨MeasurableSet.iInter fun i => (a i).1,fun p => ?_⟩
  rw [Value.all_at]
  simp only [fun i => (a i).2]
  exact ⟨fun h => (ae_all_iff.mpr h).mono fun _ x p => mem_iInter.mpr fun i => x i p,
    fun h i => h.mono fun _ x p => mem_iInter.mp (x p) i⟩

theorem some {I : Type*} [Countable I] {E : I → Set Ω} {V : I → B μ}
    (a : ∀ i, Represents (V i) (E i)) : Represents (⨆ i, V i) (⋃ i, E i) := by
  simpa only [compl_iInf,compl_iInter,compl_compl] using (all (fun i => (a i).compl)).compl
end Represents

end
end Neutral.Random
