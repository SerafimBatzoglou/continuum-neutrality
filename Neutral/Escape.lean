import Neutral.Dependency
import Neutral.LocalResult

/-! The literal negation of CH on a collapsing order. An arbitrary
name for a binary table on ω₁ cannot contain every one of the τ
pairwise distinct names in its rows on any positive cone. -/
namespace Neutral.Boolean
open Moore Moore.Iteration Moore.Syntax Moore.Branches Moore.PhiTree.Boolean
open Continuum (Index Value)
open Cardinal Continuum.Value Continuum.SmallName
open scoped Classical Flypitch bSet
noncomputable section

variable {P : Type} [Preorder P] {θ τ : Cardinal.{0}}

def same (u v : Value P) := (uᶜ ⊔ v) ⊓ (vᶜ ⊔ u)

def row (R : Graph P) (i : Level) (x : ℕ → Value P) :=
  ⨅ n, same (R i (number n)) (x n)

theorem omit_row (R : Graph P) (o : Outcome P θ τ) (lt : θ < τ) (p : P) :
    ∃ q ≤ p, ∃ x : ℕ → Value P, ∀ i, (row R i x).no.atCond q := by
  obtain ⟨F,separate⟩ := o.lower
  obtain ⟨e⟩ : Nonempty (Index ℵ₁ ≃ Level) :=
    Cardinal.eq.mp ((mk_ord_toType ℵ₁).trans level_card.symm)
  obtain ⟨u⟩ : Nonempty (ℕ ≃ Index ℵ₀) :=
    Cardinal.eq.mp (mk_nat.trans (mk_ord_toType _).symm)
  let f (j : Index τ) (n : ℕ) := F j (u n)
  let A (i : Index ℵ₁) (j : Index τ) := row R (e i) (f j)
  by_contra! bad
  refine Internal.no_partial (p := p) (o.preserves _ lt.le) (o.second.larger.trans lt) A ?_ ?_
  · intro q _ i j k a b
    by_contra ne
    obtain ⟨r,l,n,h,g⟩ := separate q _ _ ne
    obtain ⟨n,rfl⟩ := u.surjective n
    have c := (inf_at ..).mp ((all_at ..).mp a n)
    have d := (inf_at ..).mp ((all_at ..).mp b n)
    exact g _ le_rfl ((imp_at ..).mp d.1 _ l ((imp_at ..).mp c.2 _ l h))
  intro j
  refine (some_at ..).mpr ?_
  intro q l
  obtain ⟨i,h⟩ := bad q l (f j)
  by_contra! no
  exact h (fun r k u => no r k (e.symm i) (by simp only [A,e.apply_symm_apply]; exact u))

theorem different {R : Graph P} {i : Level} {x : ℕ → Value P} {q : P}
    (h : (row R i x).no.atCond q) :
    ∃ r ≤ q, ∃ n, (same (R i (number n)) (x n)).no.atCond r := by
  by_contra! all
  apply h q le_rfl
  apply (all_at ..).mpr
  intro n
  apply Value.regular
  intro r k
  by_contra! no
  exact all r k n no

def diagonal (x : ℕ → Value P) : Graph P :=
  fun i _ => x (Function.invFun number i)

theorem escaped (R : Graph P) (o : Outcome P θ τ) (lt : θ < τ) (p : P) :
    ∃ q ≤ p, ∃ S : Graph P,
      (eval (Sum.elim (fun _ => R) (fun _ => S)) (fun _ => firstLimit)
        Logic.escape).atCond q := by
  have inj : Function.Injective number :=
    fun m n e => (Bounded.Test.num_eq m n).mp (congrArg val e)
  obtain ⟨q,l,x,avoid⟩ := omit_row R o lt p
  refine ⟨q,l,diagonal x,?_⟩
  simp only [Logic.escape,eval,Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),Sum.elim_inl,Sum.elim_inr]
  apply (all_at ..).mpr
  intro i
  apply (some_at ..).mpr
  intro r k
  obtain ⟨b,d,n,a⟩ := different (Value.down _ k (avoid i))
  refine ⟨b,d,number n,((finite_val _).mpr ⟨n,rfl⟩),?_⟩
  simp only [diagonal,Function.leftInverse_invFun inj n]
  exact a


variable [Nonempty P] {p : P} {U E : Type} [Fintype U] [Fintype E]
open Continuum.Language (Matrix)
open Moore.Syntax (Q)
open Moore.PsiBool (admitted inside)

/-- A local, collapse-compatible form of Moore.PhiTree.Boolean.close_at. -/
theorem compile (o : Outcome P θ τ) (t : Syntax.Q (U ⊕ E)) (u : Option U → Obj P) (e : E → Obj P)
    (m : (admitted u).atCond p)
    (good : (eval (Sum.elim (fun i => read (u (some i))) (fun i => read (e i)))
      (fun _ => firstLimit) t).atCond p) :
    (truth (Syntax.close t).matrix (env u e)).atCond p := by
  let a : Unit ⊕ Option U ⊕ E := .inr (.inl none)
  let b : Unit ⊕ Option U ⊕ E := .inl ()
  let r : U ⊕ E → Unit ⊕ Option U ⊕ E :=
    Sum.elim (fun i => .inr (.inl (some i))) (fun i => .inr (.inr i))
  let v := env u e
  let w := env (Matrix.add (fun i => u (some i)) (point P firstLimit)) e
  let M := t.compile b a r (fun _ => a)
  change (truth ((Matrix.omega a).imp M) v).atCond p
  rw [truth_imp,imp_at]
  intro q l h
  have small : (inside (v a)).atCond q :=
    (all_at ..).mp ((admitted u).down l m) none
  have d := PsiBool.omega_eq o v a small h
  rw [← point_limit] at d
  have g : truth M w = eval (Sum.elim (fun i => read (u (some i))) (fun i => read (e i)))
      (fun _ => firstLimit) t := by
    refine (compile_ok t _ b a r (fun _ => a) w (fun _ => firstLimit) rfl rfl
      ?_ (fun _ => rfl))
    intro i
    cases i <;> rfl
  have positive : (truth M w).atCond q := by rw [g]; exact Value.down _ l good
  refine truth_subst M positive ?_
  rintro (_|((_|i)|j))
  · exact eq_refl _ _
  · exact eq_flip d
  · exact eq_refl _ _
  · exact eq_refl _ _


theorem noch (o : Outcome P θ τ) (lt : θ < τ) :
    PsiBool.sentence P Logic.noch.sentence = ⊤ := by
  refine top_unique fun p _ => (all_at ..).mpr fun u => (imp_at ..).mpr ?_
  intro q _ m
  apply (some_at ..).mpr
  intro s l
  obtain ⟨r,d,Y,b⟩ := escaped (read (u (some ()))) o lt s
  let w : Unit → Obj P := fun _ => write Y
  refine ⟨r,d,w,(all_at ..).mpr (fun _ =>
    PsiBool.inside_of_packed o.second aleph0_lt_aleph_one.le o.second.larger (write_packed Y) _),?_⟩
  apply compile o Logic.escape u w (Value.down _ (d.trans l) m)
  simpa only [w,read_write] using! b

end
end Neutral.Boolean
