import Neutral.ReadValue
import Neutral.TruthName
/-! Regular-open dependence for measurable names, indexed by all
coordinates of arbitrary products. We use a weaker guard than the full
prediction. Each successful column may use its own written real. -/
namespace Neutral.Random
open Moore Moore.Reading MeasureTheory Set Probability Probability.Input Code
open Continuum (Value)
open Continuum.Value (imp_at some_at all_at inf_at)
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

structure Names (Ω : Type) [m : MeasurableSpace Ω] where
  Z : Input Ω
  measurable : Z.full ≤ m
  f : Ω → Writer
  letters : ∀ i s, MeasurableSet {x | f x i = s}

namespace Names
variable (N : Names Ω)

def ok (δ : I) (x : Ω) := LadderAt (N.Z.C x) δ.toOrd.val ∧ x ∈ ⋃ j, N.Z.Success N.f δ j

def guard (μ : Measure Ω) : B μ :=
  ⨅ δ : I, ⨅ _ : AtLimit δ, localValue μ (N.ok δ)

theorem of_prediction {x : Ω} {z : Stream} (h : GoodLadder (N.Z.C x))
    (v : Prediction (N.Z.C x) (N.Z.X x) (N.f x) z) (δ) (l : AtLimit δ) : N.ok δ x :=
  ⟨h _ δ.toOrd.property l,N.Z.prediction_success _ l h v⟩

structure Assignment (Ω : Type) [m : MeasurableSpace Ω] (δ : I) (r : Word) where
  v : ℕ → I
  rank : ℕ → I
  valid : Valid r δ v rank
  T : Ω → Word
  bits : BitMeas m T

def gives (μ : Measure Ω) (δ : I) (r : Word) (a : Assignment Ω δ r) : B μ :=
  localValue μ (fun x => Truth (N.Z.C x) (past (N.Z.X x) δ) r a.v (a.T x) ∧
    ∀ k, N.Z.X x δ k = a.T x (2*k))

def atLevel (μ : Measure Ω) (δ : I) : B μ :=
  ⨆ r : Word, ⨆ s : Route, ⨆ a : Assignment Ω δ r,
    s.value μ N.Z.C r ⊓ N.gives μ δ r a

def answer (μ : Measure Ω) :=
  ⨆ δ : I, ⨆ _ : AtLimit δ, N.atLevel μ δ

variable {N} {p : Condition μ}

theorem valid (h : (N.guard μ).atCond p) (δ : I) (l : AtLimit δ) : Holds p (N.ok δ) :=
  value_iff.mp ((all_at ..).mp ((all_at ..).mp h δ) l)

theorem law (h : (N.guard μ).atCond p) : Compact.law (μ.restrict p.val) N.Z.C := by
  intro η v
  let i : I := Ordinal.ToType.mk ⟨η,v.1⟩
  have e : i.toOrd.val = η := by simp [i,Ordinal.ToType.toOrd]
  rw [← e]
  exact Filter.Eventually.mono (valid h i (by unfold AtLimit; rw [e]; exact v.2)) fun _ a => a.1

theorem entries (N : Names Ω) : Compact.Entries N.Z.C :=
  fun δ l n i => N.measurable _ (MeasurableSpace.measurableSet_generateFrom
    (.inr ⟨δ,l,n,i,rfl⟩))

theorem level (ans : Compact.Solves) (h : (N.guard μ).atCond p) {δ : I} (l : AtLimit δ)
    (a : N.Z.Listed N.f (μ.restrict p.val) δ) : (N.atLevel μ δ).atCond p := by
  obtain ⟨F,s,u⟩ := a
  have : Nonempty Ω := by
    obtain ⟨x,_⟩ := (valid h δ l).point
    exact ⟨x⟩
  have cv : Holds p (fun x => ∃ i, F i x = N.Z.X x δ) := by
    unfold Holds
    filter_upwards [u,valid h δ l] with x e k
    exact e k.2
  have meas (i) : MeasurableSet {x | F i x = N.Z.X x δ} := by
    rw [show {x | F i x = N.Z.X x δ} =
      ⋂ n, ({x | F i x n = true} ∩ {x | N.Z.X x δ n = true}) ∪
        ({x | F i x n = true}ᶜ ∩ {x | N.Z.X x δ n = true}ᶜ) by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_inter_iff,mem_compl_iff]
      rw [funext_iff]
      exact forall_congr' fun n => by rw [Bool.eq_iff_iff]; tauto]
    apply MeasurableSet.iInter
    intro n
    have v := N.measurable _ (N.Z.restricted δ _ (s i n))
    have w := N.measurable _ (N.Z.current δ n)
    exact (v.inter w).union (v.compl.inter w.compl)
  apply (some_at ..).mpr
  intro q qp
  obtain ⟨t,tq,i,eq⟩ := select (fun i => (meas i).nullMeasurableSet) cv qp
  obtain ⟨r,⟨c⟩⟩ := compute N.measurable (s i)
  obtain ⟨w,hread⟩ := Route.supply ans (law h) (entries N) r
  let a : Assignment Ω δ r := ⟨c.v,c.rank,c.valid,c.T,c.measurable⟩
  have gives : (N.gives μ δ r a).atCond t :=
    Holds.value (Filter.Eventually.mono eq fun x e =>
      ⟨c.truth x,fun k => (congrFun e.symm k).trans (c.roots _ _)⟩)
  refine ⟨t,tq,r,(some_at ..).mpr fun b bt => ?_⟩
  exact ⟨b,le_rfl,w,(some_at ..).mpr fun y yb =>
    ⟨y,le_rfl,a,Value.down _ (yb.trans (bt.trans (tq.trans qp))) hread,
      Value.down _ (yb.trans bt) gives⟩⟩

theorem supply (ans : Compact.Solves) (h : (N.guard μ).atCond p) : (N.answer μ).atCond p := by
  obtain ⟨b,u⟩ := N.Z.listing N.f (μ.restrict p.val) N.measurable N.letters
  obtain ⟨δ,_,l,c⟩ := above b Syntax.firstLimit
  have g := level ans h l (u δ l c)
  exact (some_at ..).mpr fun q k => ⟨q,le_rfl,δ,(some_at ..).mpr fun r t =>
    ⟨r,le_rfl,l,Value.down _ (t.trans k) g⟩⟩
end Names

def dependence (μ : Measure Ω) : B μ :=
  ⨅ N : Names Ω, (N.guard μ)ᶜ ⊔ N.answer μ

theorem dependence_top (pfa : PhiTree.PFA) (μ : Measure Ω) [IsFiniteMeasure μ] :
    dependence μ = ⊤ :=
  top_unique fun _ _ => (all_at ..).mpr fun _ =>
    (imp_at ..).mpr fun _ _ h => Names.supply (Compact.solve pfa) h
end
end Neutral.Random
