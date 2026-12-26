import Moore.HullCardinals
import Moore.LiftClosure

/-!
Countable outputs of functions in the prefix extension can be handled
without a predicate for membership in an elementary submodel of the
whole extension. Record names for the entries, with repetitions or
padding, for each finite list of parameters. The same two operations
work at all stages and for all dense families.
-/
namespace Moore.Iteration.Skolem
open Traces Set Tag
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : O}

structure OutputName (F : Language A L W B) (U : Type) (i : O) where
  claims : Plan A L → Tag A L U → Prop
  full : ∀ p, Good F i p → ∃ q, Good F i q ∧ Through F i q p ∧ ∃ t, claims q t
  down : ∀ p q x, Good F i q → Through F i q p → claims p x → claims q x
  single : ∀ p q x y, Compatible F i p q → claims p x → claims q y → x = y

namespace OutputName
variable (r : OutputName F U i)

def requests : DenseFamily A L U := fun p _ => ∃ t, r.claims p t

theorem dense : Dense F i r.requests := by
  intro p hp t
  obtain ⟨q,hq,qp,x⟩ := r.full _ hp
  exact ⟨q,t,hq,qp,le_rfl,x⟩

def Reflects {M : Set A} (N : Elementary F M U) (S : Set (Tag A L U)) : Prop :=
  N.knowsD r.requests ∧ ∀ p, Good F i p → N.knows p → ∀ x, r.claims p x → x ∈ S

theorem inside {M : Set A} {N : Elementary F M U} {S : Set (Tag A L U)}
    (ok : r.Reflects N S) (master : Master F N i) (u : U)
    {p : Plan A L} (hp : Good F i p) (mp : Contains F M i p)
    {x} (hx : r.claims p x) : x ∈ S := by
  obtain ⟨q,_,nq,_,hq,⟨y,hy⟩,pq,_⟩ := master p hp mp r.requests ok.1 r.dense u
  exact (r.single _ _ _ _ pq hx hy).symm ▸ ok.2 q hq nq y hy

end OutputName

abbrev Operations (F : Language A L W B) (U : Type) :=
  ∀ i, DenseFamily A L U → List (Tag A L U) → ℕ → OutputName F U i

namespace Operations
variable (ops : Operations F U)
def rules : Rule (Tag A L U)
  | level i :: dense D :: t => ⟨range (fun n => dense (ops i D t n).requests),countable_range _⟩
  | plan p :: level i :: dense D :: t =>
    witnesses (fun n x => (ops i D t n).claims p x) id
  | _ => ⟨∅,countable_empty⟩

variable {S : Set (Tag A L U)} {D : DenseFamily A L U} {t : List (Tag A L U)}

theorem reflects {G : Geometry F} {C : AntichainChoice U} (h : Standard G C S)
    (closed : Closed (rules ops) S) (mi : F.obj i ∈ objects S) (nd : dense D ∈ S)
    (mem : ∀ x ∈ t, x ∈ S) (n : ℕ) : (ops i D t n).Reflects h.elementary S := by
  have hl : ∀ x ∈ level i :: dense D :: t, x ∈ S := by
    simp only [List.mem_cons]
    rintro x (rfl|rfl|hx)
    · exact h.knows_level mi
    · exact nd
    exact mem x hx
  constructor
  · exact closed (level i :: dense D :: t) hl ⟨n,rfl⟩
  · intro p hp np x hx
    have arg : ∀ y ∈ plan p :: level i :: dense D :: t, y ∈ S := by
      rintro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact np
      exact hl y m
    have val := closed _ arg
    obtain ⟨y,ny,hy⟩ := witness (φ := fun k x => (ops i D t k).claims p x)
      (tag := id) val (j := n) ⟨x,hx⟩
    exact (ops i D t n).single p p y x ⟨p,hp,through_self _ _ _,through_self _ _ _⟩ hy hx ▸ (show y ∈ S from ny)

def active (i : O) (w : W) (D : DenseFamily A L U) (t : List (Tag A L U)) :
    Set (Tag A L U) :=
  {x | ∃ n p, Member F i w p ∧ (ops i D t n).claims p x}

def Internal (ops : Operations F U) (S : Set (Tag A L U)) (i : O) (w : W) (D : DenseFamily A L U) : Prop :=
  ∀ t, (∀ x ∈ t, x ∈ S) → active ops i w D t ⊆ S

theorem internal {G : Geometry F} {C : AntichainChoice U} (h : Standard G C S)
    (closed : Closed (rules ops) S) (mi : F.obj i ∈ objects S) (nd : dense D ∈ S)
    (master : Master F h.elementary i) {w : W} (filter : PrefixFilter F i w)
    {p : Plan A L} (hp : Member F i w p) (mp : Contains F (objects S) i p) (u : U) :
    Internal ops S i w D := by
  rintro t mem x ⟨n,q,hq,m⟩
  obtain ⟨v,hv,vp,vq⟩ := filter.directed _ _ hp hq
  exact (ops i D t n).inside (reflects ops h closed mi nd mem n) master u hv.1
    (contains_mono F vp mp) ((ops i D t n).down q v x hv.1 vq m)

end Operations
end
end Moore.Iteration.Skolem
