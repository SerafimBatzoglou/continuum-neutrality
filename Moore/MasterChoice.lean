import Moore.Often

/-!
If the antecedent is downward closed and the conclusion can be
obtained densely below it, master conditions allow an internal choice
of witnesses. The countably many tags attached to a witness may include
several coordinates.
-/
namespace Moore.Iteration.Skolem
open Set Traces Tag
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U] [Nonempty U]
  {F : Language A L W B} {i : O} {R : Presentation F i}
  (G : Geometry F) (C : AntichainChoice U) {X : Type*}

theorem Often.witness (P : Cond F R → Prop) (V : Cond F R → X → Prop)
    (pd : ∀ p q, q ≤ p → P p → P q) (vd : ∀ p q, q ≤ p → ∀ x, V p x → V q x)
    (ex : ∀ p, P p → ∃ q ≤ p, ∃ x, V q x)
    (tags : X → Outputs (Tag A L U)) :
    Often fun S => ∀ p, InternalAt G C S p → P p →
      ∃ q ≤ p, ∃ x, (tags x).val ⊆ S ∧ V q x := by
  let ok (p : Plan A L) (x : X) := ∃ r : Cond F R, r.plan = p ∧ V r x
  let D : DenseFamily A L U := fun p _ =>
    (¬∃ r : Cond F R, Through F i r.plan p ∧ P r) ∨ ∃ x, ok p x
  have d : Dense F i D := by
    intro p hp t
    by_cases yes : ∃ r : Cond F R, Through F i r.plan p ∧ P r
    · obtain ⟨r,le,pr⟩ := yes
      obtain ⟨q,l,x,h⟩ := ex r pr
      exact ⟨q.plan,t,q.good,through_trans F R.persistent l le,le_rfl,Or.inr ⟨x,q,rfl,h⟩⟩
    exact ⟨p,t,hp,through_self F i p,le_rfl,Or.inl yes⟩
  let choose (p : Plan A L) : Outputs (Tag A L U) :=
    if h : ∃ x, ok p x then tags h.choose else ⟨∅,countable_empty⟩
  have a : Often fun S : Set (Tag A L U) => ∀ t ∈ S, ∀ p, t = plan p → (choose p).val ⊆ S := by
    apply Often.in_set
    intro t
    cases t with
    | plan p =>
      apply (Often.include_set (choose p).property).mono
      rintro _ h _ e
      exact Tag.plan.inj e ▸ h
    | _ => exact Often.all (by simp)
  apply ((Often.include_one (dense D)).and a).mono
  rintro S ⟨nd,close⟩ p ⟨⟨h,m⟩,mp⟩ hp
  obtain ⟨r,t,nr,_,_,z,⟨q,hq,qp,qr⟩,_⟩ :=
    m p.plan p.good mp D nd d (Classical.arbitrary U)
  obtain ⟨v,rfl⟩ := R.cover hq
  have yes : ∃ x, ok r x := Or.resolve_left z (fun no => no ⟨v,qr,pd _ _ qp hp⟩)
  have known := close (plan r) nr r rfl
  rw [show choose r = tags yes.choose from dite_eq_left yes] at known
  obtain ⟨w,ew,hw⟩ := yes.choose_spec
  exact ⟨v,qp,yes.choose,known,vd w v (show Through F i v.plan w.plan by rw [ew];exact qr) _ hw⟩

omit [Nonempty U] in
theorem InternalAt.down {S : Set (Tag A L U)} {p q : Cond F R}
    (h : InternalAt G C S p) (le : q ≤ p) : InternalAt G C S q :=
  ⟨h.1,contains_mono F le h.2⟩

end
end Moore.Iteration.Skolem
