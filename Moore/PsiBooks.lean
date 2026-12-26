import Moore.PsiSchedule
import Moore.Recipe

/-!
# Separating the two graph constructions at a stage

Use the actual prefix catalogues in a PlanData. Filtration witnesses
are needed only for live ladder labels. A path witness for a real
does not require a choice of a ladder. The two dense solutions can
be chosen successively and combined by their common key.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at inf_at)
open scoped Classical

variable {P : Type} [Preorder P]

open Cardinal
open Continuum (Index)
open Continuum.BooleanTest (pull)
open Moore.Iteration (Cond Presentation Outcome)
open Moore.Coding.Data.Bounds (PlanData)

variable {θ τ : Cardinal.{0}}

def Reads (θ : Cardinal.{0}) (key : Word P) (C : Iteration.Table P) : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ a b c : O, ω₁ < a ∧ a < b ∧ b < c ∧ c < θ.ord ∧
    ∃ w : Data P,
      let g := data (tab (comparisons C)) ⊥ (unary key) w
      (filtration g a b c).atCond q ∧ (limits g a b c).atCond q

def Writes (key : Word P) (r : ℕ → Value P) : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ w : Data P,
    let g := data ⊥ (unary (letters r)) (unary key) w
    (main g).atCond q ∧ (sides g).atCond q

theorem combine (joint : ∀ (r : ℕ → Value P) (C : Iteration.Table P), Iteration.Ladder C →
    ∃ key, Reads θ key C ∧ Writes key r) : ScheduledSupply P θ := by
  intro r C valid p
  obtain ⟨key,h,k⟩ := joint r C valid
  obtain ⟨q,l,a,b,c,ha,hb,hc,lt,w,f,y⟩ := h p
  obtain ⟨u,m,v,x,g⟩ := k q
  let z : Data P := fun i => if i < 21 then w i else v i
  exact ⟨u,m.trans l,a,b,c,ha,hb,hc,lt,key,z,Value.down _ m f,Value.down _ m y,x,g⟩

universe u
variable {A : Type u} {T : Template} {M : Coding.Data A T θ τ}
variable {U : Presentation M.order θ.ord}

/-- It suffices to implement the two graph constructions for the
labels at cofinally many stages. The key may depend on the stage. -/
def BookGraphs (z : PlanData M U) : Prop :=
  ∀ α < θ.ord, ∃ j : Index θ, α ≤ j.toOrd.val ∧ ∃ key : Word (Cond _ U),
    (∀ l, Iteration.Ladder ((z.book j).catalog l) →
      Reads θ key (fun a => pull (z.project j).map ((z.book j).catalog l a))) ∧
    ∀ k, Writes key (fun n => pull (z.project j).map ((z.book j).book k n))

theorem books_supply (h : M.Bounds) (z : PlanData M U) (b : BookGraphs z) :
    ScheduledSupply (Cond _ U) θ := by
  apply combine
  intro r C valid
  obtain ⟨α,hα,f⟩ := Iteration.locate h.reg h.high h.chain.2 z.project z.book r C valid
  obtain ⟨j,hj,key,read,write⟩ := b α hα
  obtain ⟨k,l,ok,eq,table⟩ := f j hj
  have er : r = fun n => pull (z.project j).map ((z.book j).book k n) :=
    funext fun n => Value.ext fun p => Iff.of_eq (congrFun (congrFun eq n) p)
  have eC : C = fun a => pull (z.project j).map ((z.book j).catalog l a) :=
    funext fun a => Value.ext fun p => Iff.of_eq (congrFun (congrFun table a) p)
  rw [er,eC]
  exact ⟨key,read l ok,write k⟩

open scoped Flypitch bSet
open Moore.PhiTree.Boolean (closed continuumEq)
open Continuum.SmallName.Internal (atMost)

theorem plan_closed (h : M.Bounds)
    (o : Outcome (Cond _ U) θ τ) (z : PlanData M U) (b : BookGraphs z) :
    Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (atMost 2) = ⊥ ∧
    continuumEq (Cond _ U) τ = ⊤ :=
  scheduled_closed o h.lt (books_supply h z b)

/-- With the independent model availability and graph constructions,
the actual iteration gives a Boolean model at the specified continuum. -/
theorem construct_closed (h : M.Bounds) (models : Iteration.Rich M.order θ.ord)
    (graphs : ∀ (U : Presentation M.order θ.ord) (z : PlanData M U), BookGraphs z) :
    ∃ U : Presentation M.order θ.ord, Outcome (Cond _ U) θ τ ∧
      Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (closed Syntax.psi) = ⊤ ∧
      Fol.boolean_realize_sentence (_root_.V (Value (Cond _ U))) (atMost 2) = ⊥ ∧
      continuumEq (Cond _ U) τ = ⊤ := by
  obtain ⟨U,o,⟨z⟩⟩ := h.construct models
  exact ⟨U,o,plan_closed h o z (graphs _ z)⟩

open Fol in
theorem plan_no_bound (h : M.Bounds) (o : Outcome (Cond _ U) θ τ)
    (z : PlanData M U) (b : BookGraphs z) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed Syntax.psi) (atMost 2) : Fol.sentence L_ZFC)) :=
  no_bound o h.lt (supply (books_supply h z b))


end
end Moore.PsiBool
