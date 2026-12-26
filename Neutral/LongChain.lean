import Neutral.LongSize
/-! The common chain condition for both preparations. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Ordinal (ToType)
namespace Run
variable {W : Run L}

def merge (p q : Whole L) : Whole L where
  val j := if p.val j = none then q.val j else p.val j
  small := (p.small.union q.small).mono (by
    intro j m
    by_cases e : p.val j = none
    · exact .inr (fun h => m ((ite_eq_left e).trans h))
    exact .inl e)
  within := subset_univ _

theorem below (v : W.Valid) (p q : Whole L)
    (h : ∀ j, p.val j = none ∨ q.val j = p.val j) :
    W.last.le q p := by
  intro j _
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have m : (W.before j).le (q.cut j) (p.cut j) := by
      intro i l
      rw [Plan.earlier _ l,Plan.earlier _ l]
      exact ih i l trivial
    change (W j).le (q.cut j,q.val j) (p.cut j,p.val j)
    rcases h j with e|e
    · rw [e]
      exact (v j).empty m
    rw [e]
    exact (v j).same m _

theorem compat (v : W.Valid) (p q : Whole L)
    (h : ∀ i ∈ used p.val ∩ used q.val, p.val i = q.val i) :
    @Compatible _ W.last.toLE p q := by
  refine ⟨merge p q,below v p _ ?_,below v q _ ?_⟩
  · intro i
    exact or_iff_not_imp_left.mpr fun m => ite_eq_right m
  intro i
  apply or_iff_not_imp_left.mpr
  intro m
  by_cases e : p.val i = none
  · exact ite_eq_left e
  exact (ite_eq_right e).trans (h i ⟨e,m⟩)

theorem chain (v : W.Valid) (reg : θ.IsInaccessible) (b : Bounded L) :
    @Continuum.ChainCondition θ (Whole L) W.last := by
  have h := Iteration.Ground.Prepared.of_inaccessible reg
  let k (j : Stage θ) := j.toOrd.val
  let code (β : Ordinal.{0}) (l : β < θ.ord) : Stage θ :=
    ToType.mk ⟨Order.succ β,(isSuccLimit_ord reg.aleph0_lt.le).succ_lt l⟩
  let same (β : Ordinal.{0}) (p q : Whole L) := ∀ l : β < θ.ord, p.cut (code β l) = q.cut (code β l)
  intro f
  refine Moore.ChainCondition.top_cc h.regular h.large h.powers
    (fun p : Whole L => k '' used p.val) (fun p => p.small.image k) same
    (@Compatible _ W.last.toLE) ?_ ?_ (mk_ord_toType θ).ge f
  · intro β l J sz t
    have u : ¬Function.Injective (fun j => (t j).cut (code β l)) :=
      fun x => (b.past reg _).not_ge (sz.trans (mk_le_of_injective x))
    unfold Function.Injective at u
    push Not at u
    obtain ⟨i,j,e,n⟩ := u
    exact ⟨i,j,n,fun _ => e⟩
  intro β l p q e g
  apply compat v
  intro i m
  have u := g (k i) ⟨⟨i,m.1,rfl⟩,⟨i,m.2,rfl⟩⟩ i.toOrd.property
  have lt : i < code β l := by
    apply ToType.mk.symm.lt_iff_lt.mp
    change k i < (code β l).toOrd.val
    rw [show (code β l).toOrd.val = Order.succ β by simp [code,ToType.toOrd]]
    exact Order.lt_succ_of_le u
  have eq := congrArg (fun t : Past L (code β l) => t.val i) (e l)
  simpa only [Plan.cut,ite_eq_left lt] using eq

end Run
end
end Neutral.Long
