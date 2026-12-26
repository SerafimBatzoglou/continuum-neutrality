import Neutral.Lock
/-! Local semantics of countable operations on measurable names.
No simultaneous almost-sure agreement on uncountably many rows is assumed. -/
namespace Neutral.Random
open Moore Moore.PsiBool Ordinal MeasureTheory
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p q : Condition μ} {v w : B μ} {F G : Ω → Prop}

structure On (p : Condition μ) (v : B μ) (F : Ω → Prop) : Prop where
  yes : ∀ q ≤ p, v.atCond q → Holds q F
  no : ∀ q ≤ p, vᶜ.atCond q → Holds q fun x => ¬ F x

namespace On

theorem of_rep (h : Represents v {x | F x}) (p : Condition μ) : On p v F :=
  ⟨fun _ _ => (represents_iff h).mp,fun _ _ => (represents_iff h.compl).mp⟩

theorem of_local {A : Prop} (h : Local p v A) : On p v (fun _ => A) :=
  ⟨fun q l a => Filter.Eventually.of_forall fun _ => (h q l).mp a,
    fun q l a => Filter.Eventually.of_forall fun _ => (h.neg q l).mp a⟩

theorem cast (h : On p v F) (e : ∀ x, F x ↔ G x) : On p v G := by
  rwa [show G = F from (funext fun x => propext (e x)).symm]

theorem down (h : On p v F) (l : q ≤ p) : On q v F :=
  ⟨fun _ k => h.yes _ (k.trans l),fun _ k => h.no _ (k.trans l)⟩

theorem get (h : On p v F) (a : v.atCond p) : Holds p F := h.yes p le_rfl a

theorem of (h : On p v F) (e : Holds p F) : v.atCond p := by
  apply Value.regular
  intro q k
  obtain ⟨r,l,a|b⟩ := v.casesAt q
  · exact ⟨r,l,a⟩
  have m := l.trans k
  have u : Holds r (fun _ => False) := Filter.Eventually.mono
    (Filter.Eventually.and (e.down m) (h.no r m b)) fun _ t => t.2 t.1
  exact u.point.choose_spec.2.elim

theorem neg (h : On p v F) : On p vᶜ (fun x => ¬ F x) := by
  refine ⟨h.no,fun q l a => ?_⟩
  rw [compl_compl] at a
  exact Filter.Eventually.mono (h.yes q l a) fun _ t n => n t

theorem and [IsFiniteMeasure μ] (h : On p v F) (k : On p w G) :
    On p (v ⊓ w) (fun x => F x ∧ G x) := by
  refine ⟨fun q l a => Filter.Eventually.and (h.yes q l a.1) (k.yes q l a.2),?_⟩
  intro q l a
  apply value_iff.mp
  rw [compl_inf] at a
  intro r m
  obtain ⟨s,t,b|b⟩ := a r m
  · exact ⟨s,t,Filter.Eventually.mono (h.no s (t.trans (m.trans l)) b) fun _ n e => n e.1⟩
  · exact ⟨s,t,Filter.Eventually.mono (k.no s (t.trans (m.trans l)) b) fun _ n e => n e.2⟩

variable [IsFiniteMeasure μ]

theorem or (h : On p v F) (k : On p w G) : On p (v ⊔ w) (fun x => F x ∨ G x) := by
  have a := (h.neg.and k.neg).neg
  rw [compl_inf,compl_compl,compl_compl] at a
  exact a.cast fun _ => by tauto

theorem imp (h : On p v F) (k : On p w G) : On p (implies v w) (fun x => F x → G x) :=
  (h.neg.or k).cast fun _ => imp_iff_not_or.symm

theorem iff (h : On p v F) (k : On p w G) : On p (agree v w) (fun x => F x ↔ G x) :=
  ((h.imp k).and (k.imp h)).cast fun _ => iff_iff_implies_and_implies.symm

theorem allN {f : O → B μ} {A : ℕ → Ω → Prop} (h : ∀ n : ℕ, On p (f n) (A n)) :
    On p (allO ω f) (fun x => ∀ n, A n x) := by
  constructor
  · exact fun q l e => ae_all_iff.mpr fun n => (h n).yes _ l (all_num.mp e n)
  intro q l e
  apply value_iff.mp
  rw [allO,compl_iInf] at e
  intro r m
  obtain ⟨s,t,i,b⟩ := (some_at ..).mp e r m
  obtain ⟨n,a⟩ := lt_omega0.mp i.toOrd.property
  change (f i.toOrd.val)ᶜ.atCond s at b
  rw [a] at b
  exact ⟨s,t,Filter.Eventually.mono ((h n).no _ (t.trans (m.trans l)) b) fun _ z u => z (u n)⟩

theorem exN {f : O → B μ} {A : ℕ → Ω → Prop} (h : ∀ n : ℕ, On p (f n) (A n)) :
    On p (exO ω f) (fun x => ∃ n, A n x) := by
  have a := (allN (f := fun i => (f i)ᶜ) (fun n => (h n).neg)).neg
  simp only [allO,compl_iInf,compl_compl] at a
  exact a.cast fun _ => by simp

end On
end
end Neutral.Random
