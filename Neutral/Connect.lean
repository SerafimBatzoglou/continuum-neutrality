import Neutral.Escape
import Neutral.Targets

/-! Boolean introduction rules for the very same positive connectives
as in Logic. The unused output block can be filled by one admitted
input, even when the corresponding claim is false. -/
namespace Neutral.Boolean
open Moore Moore.Iteration Logic Logic.Claim
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open Continuum.SmallName (Obj truth truth_or truth_rename)
open Moore.PhiTree.Boolean (env closed)
open scoped Flypitch bSet
noncomputable section

variable {P : Type} [Preorder P] [Nonempty P] {θ τ : Cardinal.{0}}
variable {d : Obj P → Value P} {a b : Claim}

def Positive (d : Obj P → Value P) (a : Claim) : Prop :=
  ∀ (u : Option a.U → Obj P) p, (∀ i, (d (u i)).atCond p) →
    ∃ q ≤ p, ∃ e : a.E → Obj P, (∀ i, (d (e i)).atCond q) ∧
      (truth a.sentence.matrix (env u e)).atCond q

theorem iff_top : Positive (P := P) PsiBool.inside a ↔
    PsiBool.sentence P a.sentence = ⊤ := by
  constructor
  · intro h
    refine top_unique fun _ _ => (all_at ..).mpr fun u => (imp_at ..).mpr ?_
    intro q _ m
    apply (some_at ..).mpr
    intro r l
    obtain ⟨t,k,e,n,v⟩ := h u r (fun i => Value.down _ l ((all_at ..).mp m i))
    exact ⟨t,k,e,(all_at ..).mpr n,v⟩
  intro h u p m
  have v : (PsiBool.sentence P a.sentence).atCond p := by rw [h]; trivial
  obtain ⟨q,l,e,n,g⟩ := (some_at ..).mp
    ((imp_at ..).mp ((all_at ..).mp v u) p le_rfl ((all_at ..).mpr m)) p le_rfl
  exact ⟨q,l,e,(all_at ..).mp n,g⟩

theorem redL (u : Input a b → Obj P) (f : a.E → Obj P) (g : b.E → Obj P) :
    truth (a.sentence.matrix.rename (left a b)) (env u (Sum.elim f g)) =
    truth a.sentence.matrix (env (fun i => u (some (.inl i))) f) := by
  rw [truth_rename]
  apply congrArg (truth _)
  funext x
  rcases x with _|(_|_) <;> rfl

theorem redR (u : Input a b → Obj P) (f : a.E → Obj P) (g : b.E → Obj P) :
    truth (b.sentence.matrix.rename (right a b)) (env u (Sum.elim f g)) =
    truth b.sentence.matrix (env (fun i => u (some (.inr i))) g) := by
  rw [truth_rename]
  apply congrArg (truth _)
  funext x
  rcases x with _|(_|_) <;> rfl

theorem Positive.and (x : Positive d a) (y : Positive d b) : Positive d (a.conjunction b) := by
  intro u p m
  obtain ⟨q,l,f,h,e⟩ := x (fun i => u (some (.inl i))) p (fun _ => m _)
  obtain ⟨r,k,g,t,v⟩ := y (fun i => u (some (.inr i))) q (fun _ => Value.down _ l (m _))
  refine ⟨r,k.trans l,Sum.elim f g,?_,?_⟩
  · rintro (i|i)
    · exact Value.down _ k (h i)
    exact t i
  simp only [conjunction,truth]
  rw [redL (a := a) (b := b) u f g,redR (a := a) (b := b) u f g]
  exact ⟨Value.down _ k e,v⟩

theorem Positive.left (x : Positive d a) (b : Claim) : Positive d (a.disjunction b) := by
  intro u p m
  obtain ⟨q,l,f,h,e⟩ := x (fun i => u (some (.inl i))) p (fun _ => m _)
  refine ⟨q,l,Sum.elim f (fun _ => u none),?_,?_⟩
  · rintro (i|i)
    · exact h i
    exact Value.down _ l (m none)
  simp only [disjunction,truth_or]
  exact Value.le_cone.mp (((Value.le_cone.mpr e).trans_eq
    (redL (a := a) (b := b) u f (fun _ => u none)).symm).trans le_sup_left)

theorem Positive.right (a : Claim) (y : Positive d b) : Positive d (a.disjunction b) := by
  intro u p m
  obtain ⟨q,l,g,h,e⟩ := y (fun i => u (some (.inr i))) p (fun _ => m _)
  refine ⟨q,l,Sum.elim (fun _ => u none) g,?_,?_⟩
  · rintro (i|i)
    · exact Value.down _ l (m none)
    exact h i
  simp only [disjunction,truth_or]
  exact Value.le_cone.mp (((Value.le_cone.mpr e).trans_eq
    (redR (a := a) (b := b) u (fun _ => u none) g).symm).trans le_sup_right)

def Forces (P : Type) [Preorder P] [Nonempty P] (a : Claim) : Prop :=
  Fol.boolean_realize_sentence (_root_.V (Value P)) (closed a.sentence) = ⊤

theorem force_iff (o : Outcome P θ τ) : Forces P a ↔ Positive (P := P) PsiBool.inside a := by
  rw [Forces,PsiBool.closed_eq o,iff_top]

theorem first_large (o : Outcome P θ τ) (u : Forces P phi) (v : Forces P Dependency.dClaim) :
    Forces P (first a) :=
  (force_iff o).mpr (Positive.right a (((force_iff o).mp u).and ((force_iff o).mp v)))

theorem second_large (o : Outcome P θ τ) (lt : θ < τ) (u : Forces P psi) :
    Forces P (second b) :=
  (force_iff o).mpr (Positive.right _ (((force_iff o).mp u).and (iff_top.mpr (noch o lt))))

theorem path (lt : θ < τ) (r : Target.Ready Unit θ τ) (b : Claim) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Target.Effects P θ ∧
      Local.Achieves P θ τ ∧ Forces P (second b) := by
  obtain ⟨P,s,n,e,h⟩ := Target.path_result lt r
  exact ⟨P,s,n,e,h,second_large h.1 lt h.2.2.1⟩

end
end Neutral.Boolean
