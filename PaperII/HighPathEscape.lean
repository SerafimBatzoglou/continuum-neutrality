import PaperII.HighPathWriteKey
import PaperII.HighPathLower
import PaperII.Theorems
import PaperII.Fixed

/-!
# The second sentence at the joint target

The diagonal argument in Neutral.Escape applies at the endpoint
τ = θ, since it uses the strict gap above ω₁ alone.
-/
namespace PaperII.HighPath
namespace Diagonal
open Neutral Neutral.Boolean
open Moore Moore.Iteration Moore.Syntax Moore.Branches Moore.PhiTree.Boolean
open Continuum (Index Value)
open Cardinal Continuum.Value Continuum.SmallName
open scoped Classical Flypitch bSet
noncomputable section

variable {P : Type} [Preorder P] {θ τ : Cardinal.{0}}

theorem omit_row (R : Graph P) (o : Outcome P θ τ) (lt : θ ≤ τ) (p : P) :
    ∃ q ≤ p, ∃ x : ℕ → Value P, ∀ i, (row R i x).no.atCond q := by
  obtain ⟨F,separate⟩ := o.lower
  obtain ⟨e⟩ : Nonempty (Index ℵ₁ ≃ Level) :=
    Cardinal.eq.mp ((mk_ord_toType ℵ₁).trans level_card.symm)
  obtain ⟨u⟩ : Nonempty (ℕ ≃ Index ℵ₀) :=
    Cardinal.eq.mp (mk_nat.trans (mk_ord_toType _).symm)
  let f (j : Index τ) (n : ℕ) := F j (u n)
  let A (i : Index ℵ₁) (j : Index τ) := row R (e i) (f j)
  by_contra! bad
  refine Internal.no_partial (p := p) (o.preserves _ lt) (o.second.larger.trans_le lt) A ?_ ?_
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

theorem escaped (R : Graph P) (o : Outcome P θ τ) (lt : θ ≤ τ) (p : P) :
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
  simp only [Neutral.Boolean.diagonal,Function.leftInverse_invFun inj n]
  exact a



variable [Nonempty P]
theorem noch (o : Outcome P θ τ) (lt : θ ≤ τ) :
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
end Diagonal
open Cardinal Moore Neutral Neutral.Long
noncomputable section
variable {θ : K}

theorem Scheme.outcome (g : Scheme θ) (h : θ.IsInaccessible) (a : g.Adds) :
    @Iteration.Outcome _ g.run.last θ θ := by
  let _ := g.run.last
  obtain ⟨size,pr,fr,_⟩ := g.prepared h
  exact ⟨size,fr.chain,fr.second,(retains h fr).cardinals,Local.enumerates (Local.of_proper pr)
    h.aleph0_lt.le (powers h _ h.aleph0_lt) size,g.lower h a⟩

theorem Scheme.compact_adds {g : Scheme θ} (a : g.Adds) : (withCompact g).Adds :=
  a

theorem second {R : Type} [Preorder R] [Nonempty R] (o : Iteration.Outcome R θ θ)
    (a : Answers R θ) : Realizes R Q θ := by
  open Boolean in
    exact ⟨(force_iff o).mpr (Positive.right _
      (((force_iff o).mp (Display.psi a o)).and (iff_top.mpr (Diagonal.noch o le_rfl)))),
      Product.value o.upper o.lower⟩

theorem at_joint (h : θ.IsInaccessible) : AtCardinal θ θ Q := by
  let g := initial θ
  let _ := (withCompact g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have o := (withCompact g).outcome h (Scheme.compact_adds (Scheme.initial_adds θ))
  exact ⟨_,_,_,retains h ⟨o.chain,o.second⟩,second o (answers g h)⟩

end
end PaperII.HighPath
