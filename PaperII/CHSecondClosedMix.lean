import PaperII.CHSecondHull
import PaperII.HighPathClosed
/-! # Universal choices of names along complete projections -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

namespace ClosedStep
open HighPath
open HighPath.Tag (before next after)
open Moore.Iteration.Skolem (Often)
open CHSecond.Stages (Base Lang)

variable (A : HighPath.Block P (Option E)) {p q : P} {x y : P × Option E}
  {a b : Option E} {m : Base P E} {C : Set (Base P E)}

theorem universal (D : P → Option E → Prop)
    (down : ∀ {p q a b}, A.order.le (q,b) (p,a) → D p a → D q b)
    (reg : ∀ p a, (∀ q ≤ p, ∃ r ≤ q, D r a) → D p a) :
    ∃ a, ∀ p, (∃ b, D p b) → D p a := by
  obtain ⟨U,s,h,v⟩ := antichain {p | ∃ a, D p a}
  choose f hf using (show ∀ t : U, ∃ a, D t.val a from fun t => s t.property)
  have anti (i j : U) (l : Compatible i.val j.val) : i = j :=
    Subtype.ext (Classical.byContradiction fun ne => h i.property j.property ne l)
  obtain ⟨a,k⟩ := A.choose _ Subtype.val anti f
  refine ⟨a,?_⟩
  rintro p ⟨b,w⟩
  apply reg
  intro q l
  obtain ⟨t,u,r,z,i⟩ := v q ⟨b,down (A.same l _) w⟩
  exact ⟨r,z,down (A.order.le_trans _ _ _ (A.same i _) (k ⟨t,u⟩).1) (hf ⟨t,u⟩)⟩

theorem reg_le (h : ∀ q ≤ p, ∃ r ≤ q, A.order.le (r,a) (r,b)) : A.order.le (p,a) (p,b) :=
  A.regular _ _ _ h

theorem reg_lift (h : ∀ q ≤ p, ∃ r ≤ q, Towers.lifted A.order m (r,a)) :
    Towers.lifted A.order m (p,a) := by
  intro D d e y l
  obtain ⟨r,k,g⟩ := h y.1 (A.base l)
  obtain ⟨z,u,v,t,b,s⟩ := g D d e (r,y.2) (A.lower k l)
  exact ⟨z,u,v,t,A.order.le_trans _ _ _ b (A.same k _),s⟩

def Handles (C : Set (Base P E)) (x : P × Option E) (p : P) (a : Option E) :=
  A.order.le (p,a) (p,x.2) ∧ ∀ m ∈ C, Towers.lifted A.order m (p,a)

theorem represent (C : Set (Base P E)) (x : P × Option E) :
    ∃ a, ∀ p, (∃ b, Handles A C x p b) → Handles A C x p a := by
  apply universal
  · intro p q a b l h
    exact ⟨A.order.le_trans _ _ _ (A.restrict l) (A.lower (A.base l) h.1),
      fun _ v => HighPath.Generic.below (h.2 _ v) l⟩
  intro p a h
  exact ⟨reg_le A fun q l => (h q l).imp fun _ t => ⟨t.1,t.2.1⟩,
    fun m k => reg_lift A fun q l => (h q l).imp fun _ t => ⟨t.1,t.2.2 _ k⟩⟩

def selected (C : Set (Base P E)) (x : P × Option E) :=
  (x.1,(represent A C x).choose)

def remember (C : Set (Base P E)) (m : Base P E) :=
  ∀ n ∈ C, n.Countable → ∀ x, next x ∈ n → next (selected A C x) ∈ m

theorem suitable : Towers.Suitable (remember A) := by
  intro C c
  let S := {n ∈ C | n.Countable}
  have sm : S.Countable := c.mono fun _ m => m.1
  have b (n) (k : n ∈ S) : (next ⁻¹' n).Countable :=
    k.2.preimage (show Function.Injective (next (P := P) (Q := P × Option E)) from
      fun _ _ => HighPath.Tag.next.inj)
  exact (Often.include_set (sm.biUnion fun n k =>
    (b n k).image (next (P := P) ∘ selected A C))).mono
    fun _ w n i h _ t => w (mem_biUnion (show n ∈ S from ⟨i,h⟩) (mem_image_of_mem _ t))

theorem common_bound (cl : A.Closed) (z : ℕ → P × Option E)
    (d : ∀ n, A.order.le (z (n+1)) (z n)) :
    ∃ a, ∀ p, (∀ n, p ≤ (z n).1) → ∀ n, A.order.le (p,a) (z n) := by
  let D (p : P) (a : Option E) := ∀ n, A.order.le (p,a) (p,(z n).2)
  have down {p q a b} (l : A.order.le (q,b) (p,a)) (g : D p a) : D q b :=
    fun n => A.order.le_trans _ _ _ (A.restrict l) (A.lower (A.base l) (g n))
  have reg p a (g : ∀ q ≤ p, ∃ r ≤ q, D r a) : D p a :=
    fun n => reg_le A fun q l => (g q l).imp fun _ k => ⟨k.1,k.2 n⟩
  obtain ⟨a,k⟩ := universal A D down reg
  refine ⟨a,fun p l n => A.order.le_trans _ _ _ ?_ (A.same (l n) _)⟩
  exact k p (cl p (fun n => (z n).2) (fun i => A.lower (l (i+1)) (d i))) n

end ClosedStep

end
end PaperII.Small
