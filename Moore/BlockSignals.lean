import Moore.BlockLanguage
import Moore.World
import Moore.Log

/-!
Positive signals for the finite block alphabet. A positive entry asks
for a decision of its own bit, a negative entry for the opposite bit.
The other checks use ground objects alone.
-/
namespace Moore.Mixed.Block
open Set Branches Traces
open Continuum (Index Cohen)
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q : Type} {A : Type u}
  {τ : Cardinal.{0}}

structure Check (path : Idx → Branch T.tree) (vote : Idx × ℕ → Bool → Prop)
    (r : Raw Idx V) : Prop where
  branch : ∀ a ∈ r.branch, Present path a ∧ vote a.1 a.2.1
  unique : ∀ a ∈ r.branch, ∀ b ∈ r.branch, a.1 = b.1 → a = b
  color : ∀ a ∈ r.color, Present path a.1 ∧ vote a.1.1 (!a.1.2.1)
  safe : ∀ a ∈ r.color, ∀ b ∈ r.color, ¬ Conflict path a b

theorem check_iff (D : Plan T Idx) (r : Raw Idx V) :
    Check D.path (fun k d => bit D k = d) r ↔ Valid D r := by
  have eq (x y : Bool) : y = (!x) ↔ x = (!y) := by cases x <;> cases y <;> simp
  constructor
  · intro h
    exact ⟨fun a m => ⟨(h.branch a m).1,(h.branch a m).2.symm⟩,h.unique,
      fun a m => ⟨(h.color a m).1,(eq _ _).mp (h.color a m).2⟩,h.safe⟩
  · intro h
    exact ⟨fun a m => ⟨(h.branch a m).1,(h.branch a m).2.symm⟩,h.unique,
      fun a m => ⟨(h.color a m).1,(eq _ _).mpr (h.color a m).2⟩,h.safe⟩

namespace Table
variable (C : Table T Idx S)

def skeleton (frame : Traces.Frame A) (shape : O → Set A → Prop) :
    Iteration.Skeleton A (Alphabet J Idx V) (C.OrderSpace V) where
  toFrame := frame
  shape := shape
  value k d := C.interpret k (unpack d)
  blank k := C.interpret_blank k

def row (k : O) (s : Idx → Word) : Plan T Idx :=
  ⟨s,C.paths (C.stage k),C.sides (C.stage k)⟩

variable (H : Iteration.Skeleton A (Alphabet J Idx V) (C.OrderSpace V)) (k : O)
  [Preorder Q] (toPlan : Q → Iteration.Plan A (Alphabet J Idx V))
  (b : Iteration.Books Q Idx)

def vote (p : Iteration.Plan A (Alphabet J Idx V)) (u : Idx × ℕ) (d : Bool) : Prop :=
  ∃ q, H.before k p (toPlan q) ∧
    (if d then (b.book u.1 u.2).atCond q else (b.book u.1 u.2).no.atCond q)

def accepts (d : Option (Alphabet J Idx V)) (p : Iteration.Plan A (Alphabet J Idx V)) :=
  pack (unpack d) = d ∧
    Check (C.paths (C.stage k)) (C.vote H k toPlan b p) (unpack d)

theorem nil (p : Iteration.Plan A (Alphabet J Idx V)) :
    C.accepts H k toPlan b none p := by
  refine ⟨ite_eq_left rfl,?_⟩
  constructor <;> simp [unpack,blank]

theorem vote_down {p q} (h : H.before k p q) {u d}
    (a : C.vote H k toPlan b q u d) : C.vote H k toPlan b p u d := by
  obtain ⟨z,le,m⟩ := a
  exact ⟨z,H.trans h le,m⟩

theorem accepts_down {p q} (h : H.before k p q) {d}
    (a : C.accepts H k toPlan b d q) : C.accepts H k toPlan b d p :=
  ⟨a.1,fun x m => ⟨(a.2.branch x m).1,C.vote_down H k toPlan b h (a.2.branch x m).2⟩,
    a.2.unique,fun x m => ⟨(a.2.color x m).1,C.vote_down H k toPlan b h (a.2.color x m).2⟩,
    a.2.safe⟩

def Agrees (G : Set (Iteration.Plan A (Alphabet J Idx V))) (s : Idx → Word) : Prop :=
  ∀ u d, s u.1 u.2 = d ↔ ∃ p ∈ G, C.vote H k toPlan b p u d

def Aligned : Prop :=
  ∀ k d, H.value k d = C.interpret k (unpack d)

variable (D : O → Iteration.Signals A (Alphabet J Idx V))
  {G : Set (Iteration.Plan A (Alphabet J Idx V))}

theorem accepted_iff {i : O} (eq : (D (Order.succ i)).accepts =
    C.accepts H (Order.succ i) toPlan b)
    (dir : H.Directed D i G) {s} (ok : C.Agrees H (Order.succ i) toPlan b G s)
    (d : Option (Alphabet J Idx V)) :
    (H.language D).allowed (Order.succ i) G d ↔ Allowed (C.row (Order.succ i) s) d := by
  let k := Order.succ i
  constructor
  · rintro ((rfl|e)|⟨p,⟨q,hq,le⟩,m⟩)
    · exact allowed_empty _
    · exact (dir.nonempty.ne_empty e).elim
    · rw [eq] at m
      have a := C.accepts_down H k toPlan b le m
      exact ⟨a.1,(check_iff _ _).mp
        ⟨fun x mx => ⟨(a.2.branch x mx).1,(ok _ _).mpr ⟨q,hq,(a.2.branch x mx).2⟩⟩,
         a.2.unique,fun x mx => ⟨(a.2.color x mx).1,(ok _ _).mpr
           ⟨q,hq,(a.2.color x mx).2⟩⟩,a.2.safe⟩⟩
  · intro h
    have hit (u : Idx × ℕ) (_ : u ∈ sites (unpack d)) :
        ∃ p ∈ G, ∀ w, H.Sat k w p →
          ∃ q ∈ w, C.vote H k toPlan b q u (s u.1 u.2) := by
      obtain ⟨p,hp,v⟩ := (ok u _).mp rfl
      exact ⟨p,hp,fun _ ⟨q,hq,le⟩ => ⟨q,hq,C.vote_down H k toPlan b le v⟩⟩
    obtain ⟨p,hp,hv⟩ := dir.finite H D (sites (unpack d)).finite_toSet
      (fun u w => ∃ q ∈ w, C.vote H k toPlan b q u (s u.1 u.2)) hit
    have all (u) (m : u ∈ sites (unpack d)) : C.vote H k toPlan b p u (s u.1 u.2) := by
      obtain ⟨q,mq,v⟩ := hv _ (H.sat_self k p) u m
      rwa [← mem_singleton_iff.mp mq]
    refine Or.inr ⟨p,⟨p,hp,H.refl _ _⟩,?_⟩
    rw [eq]
    have a := (check_iff _ _).mpr h.2
    refine ⟨h.1,?_,a.unique,?_,a.safe⟩
    · intro x mx
      refine ⟨(a.branch x mx).1,?_⟩
      rw [← (a.branch x mx).2]
      exact all _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst mx))
    · intro x mx
      refine ⟨(a.color x mx).1,?_⟩
      rw [← (a.color x mx).2]
      exact all _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => x.1.1) mx))

end Table
end
end Moore.Mixed.Block
