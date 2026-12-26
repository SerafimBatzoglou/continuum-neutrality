import Neutral.Past
/-! Countable well-founded NOR expressions for the sigma algebra of the earlier data. -/
namespace Neutral.Probability
open Moore Moore.Reading MeasureTheory MeasurableSpace Set
open scoped Classical
noncomputable section
variable {Ω : Type*} {R : Input Ω} {δ : I}

inductive Label (δ : I) where
  | off
  | on
  | history (i : Iio δ) (k : ℕ)
  | ladder (d : I) (l : AtLimit d) (k : ℕ) (j : I)

def Label.eval (R : Input Ω) (x : Ω) : Label δ → Prop
  | .off => False
  | .on => True
  | .history i k => R.X x i.val k = true
  | .ladder d _ k j => R.C x d.toOrd.val k = j.toOrd.val

structure Circuit (R : Input Ω) (δ : I) where
  A : Type
  small : Countable A
  root : A
  gate : A → Label δ
  sub : A → A → Prop
  rank : A → I
  decrease : ∀ a b, sub a b → rank b < rank a
  yes : Ω → A → Prop
  truth : ∀ x a, yes x a ↔ ¬ (gate a).eval R x ∧ ¬ ∃ b, sub a b ∧ yes x b

namespace Circuit
attribute [instance] Circuit.small

variable {J : Type} [Countable J] (g : Label δ) (c : J → Circuit R δ)

abbrev Nodes := Σ j, (c j).A

def edge : Nodes c → Nodes c → Prop
  | ⟨j,a⟩,⟨i,b⟩ => ∃ e : i = j, (c j).sub a (e ▸ b)

omit [Countable J] in
theorem children {j : J} (a : (c j).A) (P : Nodes c → Prop) :
    (∃ b, edge c ⟨j,a⟩ b ∧ P b) ↔ ∃ b, (c j).sub a b ∧ P ⟨j,b⟩ := by
  constructor
  · rintro ⟨⟨i,b⟩,⟨e,h⟩,p⟩
    subst i
    exact ⟨b,h,p⟩
  · rintro ⟨b,h,p⟩
    exact ⟨⟨j,b⟩,⟨rfl,h⟩,p⟩

def link : Option (Nodes c) → Option (Nodes c) → Prop
  | _,none => False
  | none,some ⟨j,a⟩ => a = (c j).root
  | some a,some b => edge c a b

def joined (x : Ω) : Option (Nodes c) → Prop
  | none => ¬ g.eval R x ∧ ¬ ∃ j, (c j).yes x (c j).root
  | some ⟨j,a⟩ => (c j).yes x a

def nor : Circuit R δ :=
  let r : Nodes c → I := fun a => (c a.1).rank a.2
  let t := Reading.bound (countable_range r)
  { A := Option (Nodes c)
    small := inferInstance
    root := none
    gate := fun a => a.elim g (fun b => (c b.1).gate b.2)
    sub := link c
    rank := fun a => a.elim t.choose r
    decrease := by
      rintro (_|⟨j,a⟩) (_|⟨i,b⟩) h
      · exact False.elim h
      · exact t.choose_spec _ ⟨⟨i,b⟩,rfl⟩
      · exact False.elim h
      · obtain ⟨e,u⟩ := h
        subst i
        exact (c j).decrease a b u
    yes := joined g c
    truth := by
      rintro x (_|⟨j,a⟩)
      · change (¬ g.eval R x ∧ ¬ ∃ j, (c j).yes x (c j).root) ↔
          ¬ g.eval R x ∧ ¬ ∃ b, link c none b ∧ joined g c x b
        refine and_congr_right fun _ => not_congr ⟨?_,?_⟩
        · rintro ⟨j,h⟩
          exact ⟨some ⟨j,(c j).root⟩,rfl,h⟩
        · rintro ⟨(_|⟨j,b⟩),e,h⟩
          · exact False.elim e
          · change b = _ at e
            subst b
            exact ⟨j,h⟩
      · change (c j).yes x a ↔ ¬ ((c j).gate a).eval R x ∧ _
        rw [(c j).truth]
        refine and_congr_right fun _ => not_congr ?_
        refine (children c a (fun b => joined g c x (some b))).symm.trans ?_
        constructor
        · rintro ⟨b,h,p⟩
          exact ⟨some b,h,p⟩
        · rintro ⟨(_|b),h,p⟩
          · exact False.elim h
          · exact ⟨b,h,p⟩ }

end Circuit

def Rep (R : Input Ω) (δ : I) (E : Set Ω) :=
  ∃ c : Circuit R δ, ∀ x, c.yes x c.root ↔ x ∈ E

theorem Rep.compl {E : Set Ω} (h : Rep R δ E) : Rep R δ Eᶜ := by
  obtain ⟨c,h⟩ := h
  refine ⟨Circuit.nor .off (fun _ : Unit => c),fun x => ?_⟩
  change (¬ False ∧ ¬ ∃ _ : Unit, c.yes x c.root) ↔ x ∉ E
  simp [h]

theorem Rep.gen (g : Label δ) : Rep R δ {x | g.eval R x} := by
  let F : Empty → Circuit R δ := Empty.elim
  have h : Rep R δ {x | g.eval R x}ᶜ := by
    refine ⟨Circuit.nor g F, fun x => ?_⟩
    change (¬ g.eval R x ∧ ¬ ∃ j, (F j).yes x (F j).root) ↔ ¬ g.eval R x
    exact ⟨And.left,fun t => ⟨t,fun ⟨j,_⟩ => j.elim⟩⟩
  simpa only [compl_compl] using h.compl

theorem represent {E : Set Ω} (h : MeasurableSet[R.earlier δ] E) : Rep R δ E := by
  unfold Input.earlier at h
  induction E,h using generateFrom_induction with
  | hC E e _ =>
    rcases e with ⟨i,h,k,rfl⟩|⟨d,l,k,j,rfl⟩
    · exact Rep.gen (.history ⟨i,h⟩ k)
    · exact Rep.gen (.ladder d l k j)
  | empty => exact Rep.gen .off
  | compl E _ ih => exact ih.compl
  | iUnion f _ ih =>
    unfold Rep at ih
    choose c hc using ih
    have g : Rep R δ (⋃ n, f n)ᶜ := by
      refine ⟨Circuit.nor .off c,fun x => ?_⟩
      change (¬ False ∧ ¬ ∃ n, (c n).yes x (c n).root) ↔ x ∉ ⋃ n, f n
      simp [hc]
    simpa only [compl_compl] using g.compl

end
end Neutral.Probability
