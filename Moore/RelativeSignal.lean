import Moore.RelativeSelector

/-!
Application to the actual signal and the common block order. The
prefix, admissions, and projected order all refer to ground data.
-/
namespace Moore.Relative
open Set Traces Mixed.Block
open Iteration (Presentation Cond Skeleton Signals Books)
open Iteration.Skolem (Sparse)
noncomputable section

universe u
variable {A : Type u} {P Idx V J S : Type} [Preorder P] {T : Template}
  {C : Table T Idx S} {i : O}
  {H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V)}
  {D : O → Signals A (Alphabet J Idx V)}
  {R : Presentation (H.language D) i}
  {b : Books (Cond _ R) Idx}

theorem vote_eq (p : Cond _ R) :
    C.vote H (Order.succ i) (fun q : Cond _ R => q.plan) b p.plan = votes b.book p := by
  funext k d
  apply propext
  constructor
  · rintro ⟨q,l,w⟩
    exact (votes_ok b.book).down (show p ≤ q from (H.through D _ _ _).mpr l) w
  exact fun w => ⟨p,H.refl _ _,w⟩

abbrev Item (J Idx V P : Type) := Option (Alphabet J Idx V) × P

def raw (a : Item J Idx V P) : Label Idx V P := (unpack a.1,a.2)

def Combine (H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V))
    (D : O → Signals A (Alphabet J Idx V)) {R : Presentation (H.language D) i}
    (p : Cond _ R) (x y : Item J Idx V P) : Prop :=
  ∃ z : Item J Idx V P, (D (Order.succ i)).accepts z.1 p.plan ∧
    H.value (Order.succ i) z.1 ≤ H.value (Order.succ i) x.1 ∧
    H.value (Order.succ i) z.1 ≤ H.value (Order.succ i) y.1 ∧
    z.2 ≤ x.2 ∧ z.2 ≤ y.2

variable (eq : (D (Order.succ i)).accepts =
    C.accepts H (Order.succ i) (fun q : Cond _ R => q.plan) b)
  (al : C.Aligned H) {words : Idx → Word}
  (cc : Static (Cond _ R) P (C.row (Order.succ i) words))

omit [Preorder P] in
include eq in
theorem accepted (p : Cond _ R) (x : Item J Idx V P)
    (yes : (D (Order.succ i)).accepts x.1 p.plan) :
    Check (C.paths (C.stage (Order.succ i))) (votes b.book p) (raw x).1 := by
  rw [eq] at yes
  rw [← vote_eq]
  exact yes.2

include eq al in
theorem combine {p : Cond _ R} {x y : Item J Idx V P}
    (h : Together (C.row (Order.succ i) words) (votes b.book) p (raw x) (raw y)) :
    Combine H D p x y := by
  obtain ⟨z,ok,a,d,e,f⟩ := h
  refine ⟨(pack z.1,z.2),?_,?_,?_,e,f⟩
  · rw [eq,Table.accepts,vote_eq]
    simp only [unpack_pack]
    exact ⟨trivial,ok⟩
  · rw [al,al]
    simp only [unpack_pack]
    exact a
  rw [al,al]
  simp only [unpack_pack]
  exact d

include eq al cc in
theorem indices {I : Type} (q : I → Cond _ R) (a : I → Item J Idx V P)
    (ok : ∀ j, (D (Order.succ i)).accepts (a j).1 (q j).plan)
    (anti : ∀ j k, j ≠ k → ∀ s ≤ q j, s ≤ q k → ¬ Combine H D s (a j) (a k))
    (p : Cond _ R) : ∃ s ≤ p, {j | Continuum.Compatible s (q j)}.Countable := by
  refine cc.indices (votes_ok b.book) q (raw ∘ a) (fun j => accepted eq _ _ (ok j)) ?_ p
  rintro j k ne ⟨s,sj,sk,co⟩
  exact anti j k ne s sj sk (combine eq al (words := words) co)

include eq al cc in
theorem selector {X : Type*} (a : X → Item J Idx V P) (accept : Cond _ R → X → Prop)
    (down : ∀ p q, q ≤ p → ∀ x, accept p x → accept q x)
    (ok : ∀ p x, accept p x → (D (Order.succ i)).accepts (a x).1 p.plan) :
    ∃ M : Sparse R X, (∀ p, ∀ x ∈ M.output p, accept p x) ∧
      ∀ p x, accept p x → ∃ q ≤ p, ∃ y ∈ M.output q, Combine H D q (a x) (a y) := by
  obtain ⟨M,good,all⟩ := cc.selector (votes_ok b.book) (raw ∘ a) accept down
    (fun p x h => accepted eq p _ (ok p x h))
  refine ⟨M,good,?_⟩
  intro p x h
  obtain ⟨q,le,y,m,co⟩ := all p x h
  exact ⟨q,le,y,m,combine eq al co⟩

end
end Moore.Relative
