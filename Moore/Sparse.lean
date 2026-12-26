import Moore.HullRich
import Moore.ForcedStarts

/-!
A sparse relation may have many possible outputs over the entire forcing.
It suffices that below densely many conditions the union of all further
outputs is countable. Two ground hull rules reflect every actual output
below a master condition.
-/
namespace Moore.Iteration.Skolem
open Moore.Traces Set Tag
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : O} {R : Presentation F i}

structure Sparse (R : Presentation F i) (T : Type*) where
  output : Cond F R → Set T
  down : ∀ {p q}, q ≤ p → output p ⊆ output q
  localCount : ∀ p, ∃ q ≤ p, {x | ∃ r ≤ q, x ∈ output r}.Countable

namespace Sparse
variable (H : Sparse R (Tag A L U))

def possible (p : Plan A L) : Set (Tag A L U) :=
  {x | ∃ r, Through F i (Cond.plan r) p ∧ x ∈ H.output r}

def request : DenseFamily A L U := fun p _ => (H.possible p).Countable

theorem dense : Dense F i H.request := by
  intro p hp t
  obtain ⟨u,rfl⟩ := R.cover hp
  obtain ⟨q,le,c⟩ := H.localCount u
  exact ⟨q.plan,t,q.good,le,le_rfl,c⟩

theorem reflect {S : Set (Tag A L U)} {G : Geometry F} {C : AntichainChoice U}
    (h : Standard G C S) (m : Master F h.elementary i)
    (known : Tag.dense H.request ∈ S)
    (closed : ∀ p, plan p ∈ S → (H.possible p).Countable → H.possible p ⊆ S)
    (u : U) {p : Cond F R} (hp : Contains F (objects S) i p.plan) :
    H.output p ⊆ S := by
  obtain ⟨q,t,nq,_,_,d,⟨r,hr,rp,rq⟩,_⟩ := m _ p.good hp H.request known H.dense u
  obtain ⟨v,rfl⟩ := R.cover hr
  exact fun x hx => closed q nq d ⟨v,rq,H.down (show v ≤ p from rp) hx⟩

end Sparse

abbrev Kernel (R : Presentation F i) (U : Type) :=
  List (Tag A L U) → Sparse R (Tag A L U)

namespace Kernel
variable (H : Kernel R U)

def rules : Rule (Tag A L U)
  | plan p :: t =>
    if h : ((H t).possible p).Countable then ⟨_,h⟩ else ⟨∅,countable_empty⟩
  | _ => ⟨∅,countable_empty⟩

def both : Rule (Tag A L U) := together
  (fun t => ⟨{Tag.dense (H t).request},countable_singleton _⟩) (rules H)

theorem reflects {S : Set (Tag A L U)} {G : Geometry F} {C : AntichainChoice U}
    (h : Standard G C S) (closed : Closed (both H) S) (m : Master F h.elementary i)
    (u : U) {p : Cond F R} (hp : Contains F (objects S) i p.plan)
    (t : List (Tag A L U)) (ht : ∀ x ∈ t, x ∈ S) : (H t).output p ⊆ S := by
  obtain ⟨a,b⟩ := closed_union.mp closed
  refine (H t).reflect h m (a t ht rfl) ?_ u hp
  intro q nq cnt
  have e := b (plan q :: t) (by simp [nq]; exact ht)
  simpa only [rules,dite_eq_left cnt] using e

end Kernel
end
end Moore.Iteration.Skolem
