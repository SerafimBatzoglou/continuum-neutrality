import PaperII.CHFirstProject
/-! # Narrow witnesses to the literal matrix at a single step -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Cardinal
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


variable [Nonempty P]
open Moore.Bounded (Test)
open Continuum.Language (Matrix)

variable {θ κ : Cardinal.{0}}

omit [Nonempty P] in
theorem narrower (lt : κ < θ) (x : SmallName κ P) :
    Narrow (x.widen lt.le) ∧ (x.widen lt.le).interpretation = x.interpretation := by
  induction x with
  | node I h a x ih =>
    rw [SmallName.widen,Narrow,interpretation,interpretation]
    refine ⟨⟨h.trans_lt lt,fun i => (ih i).1⟩,?_⟩
    congr 1
    exact funext fun i => (ih i).2

theorem narrow_tuple {X : Type} [Fintype X] (v : X → Obj P) (inf : ℵ₀ ≤ κ)
    (pBound : #P ≤ κ) (lt : κ < θ) (b : ∀ i, Packed κ (v i)) (p : P) :
    ∃ q ≤ p, ∃ w : X → SmallName θ P, (∀ i, Narrow (w i)) ∧
      ∀ i, (v i =ᴮ (w i).interpretation).atCond q := by
  have small : AntichainBound κ P := fun s _ => (mk_set_le s).trans pBound
  let f := fun t : SmallName.Tree κ P => t.name.interpretation
  obtain ⟨q,l,y,m⟩ := PhiTree.Boolean.local_tuple f v
    (p := p) (fun i => Packed.in_domain inf small.collects le_rfl (b i) p)
  refine ⟨q,l,fun i => (y i).name.widen lt.le,fun i => (narrower lt _).1,fun i => ?_⟩
  rw [(narrower lt _).2]
  exact m i

namespace ReadingData
variable (R : ReadingData e)

theorem response_packed (t : ℵ₁ ≤ κ) (k : #(Fiber e) ≤ κ) (l : (Order.succ c).card ≤ κ)
    (r : ACode.E) : Packed κ (R.response r) := by
  have inf := aleph0_lt_aleph_one.le.trans t
  have ar (F) : Packed κ (arithName (Fiber e) F) :=
    write_packed inf (card_omega0.le.trans inf) _ _
  unfold response
  split
  · next h =>
    refine Packed.ground_packed inf _ ((Ordinal.card_le_card
      (bounded (ltC K).le (K.ab.trans K.bc).le K.bc.le _ (decide_eq_true h)).le).trans l)
  split
  · exact write_packed inf l _ _
  split
  · exact ar _
  split
  · exact ar _
  split
  · exact R.pool_packed t k
  split
  · exact R.rel_packed t k
  exact ar _

theorem witnesses (big : ℵ₁ < θ) (size : #(Fiber e) < θ) (sm : c < θ.ord) (p : Fiber e) :
    ∃ q ≤ p, ∃ w : ACode.E → SmallName θ (Fiber e), (∀ i, Narrow (w i)) ∧
      ∀ i, (R.response i =ᴮ (w i).interpretation).atCond q := by
  have t := (aleph0_lt_aleph_one.trans big).le
  have l : (Order.succ c).card < θ := lt_ord.mp ((isSuccLimit_ord t).succ_lt sm)
  let κ := max ℵ₁ (max #(Fiber e) (Order.succ c).card)
  have a : ℵ₁ ≤ κ := le_max_left _ _
  have d : #(Fiber e) ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  exact narrow_tuple R.response (aleph0_lt_aleph_one.le.trans a) d (max_lt big (max_lt size l))
    (R.response_packed a d ((le_max_right _ _).trans (le_max_right _ _))) p

include R in
theorem answer (big : ℵ₁ < θ) (size : #(Fiber e) < θ) (sm : c < θ.ord)
    {t : Fiber e} (top : ∀ p, p ≤ t) (u : Option ACode.U → SmallName θ (Fiber e))
    (h : Projects D e (SmallName.interpretation ∘ u)) :
    Long.Answer big ACode.a t u := by
  intro p
  obtain ⟨q,l,w,n,eq⟩ := R.witnesses big size sm p
  refine ⟨q,l,w,n,(check_value ..).mp ?_⟩
  let v : ACode.Free → Obj (Fiber e) := SmallName.interpretation ∘ Long.layout big ACode.a t u w
  change (truth ((Language.Matrix.omega (.inr (.inl none) : ACode.Free)).imp
    ((Bounded.guard.imp ACode.reading).compile ACode.slot)) v).atCond q
  have pack : Packed θ (v (.inr (.inl none))) :=
    subtree (aleph0_lt_aleph_one.trans big).le (u none)
  rw [truth_imp,imp_at,Preparation.Batch.wider_omega v _ (aleph0_lt_aleph_one.trans big).le pack]
  intro r m omega
  apply truth_subst _ (R.reading h r)
  rintro (_|((_|i)|i))
  · change (ground _ ω₁ =ᴮ (ordName big t ω₁ le_rfl).interpretation).atCond r
    rw [ord_eq big top]
    exact eq_refl _ _
  · exact eq_flip omega
  · exact eq_refl _ _
  exact Value.down _ m (eq i)

end ReadingData

theorem answer (big : ℵ₁ < θ) {t : P} (top : ∀ p, p ≤ t) (sm : c < θ.ord)
    (u : Option ACode.U → SmallName θ P)
    (e : Mix.Coding ((Input.readInput u).task K).system E)
    (size : #(Fiber e) < θ) (h : Total P) (k : Total (Fiber e)) :
    Long.Answer big ACode.a (Fiber.lift e t) (SmallName.map (Fiber.lift e) ∘ u) :=
  ReadingData.answer ⟨h,k⟩ big size sm (Fiber.high top) _ (PassUp.projects big top u e)

end
end PaperII.CHFirst
