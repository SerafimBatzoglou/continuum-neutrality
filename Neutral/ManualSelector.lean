import Neutral.ManualBlock
import Moore.GroundSelector

/-! Moore.RelativeSignal and Moore.GroundSelector specialized to the
manual. The common-refinement and sparse-manualSelector arguments still work
for exactly the labels present at this stage. -/
namespace Moore.Relative
open Set Traces Mixed.Block
open Iteration (Presentation Cond Skeleton Signals Manual)
open Iteration.Skolem (Sparse)
noncomputable section

universe u
variable {A : Type u} {P Idx V J S : Type} [Preorder P] {T : Template}
  {C : Table T Idx S} {i : O}
  {H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V)}
  {D : O → Signals A (Alphabet J Idx V)}
  {R : Presentation (H.language D) i}
  {b : Manual (Cond _ R) Idx}

theorem manualVote (p : Cond _ R) :
    C.stageVote H (Order.succ i) (fun q : Cond _ R => q.plan) b p.plan = votes b.book p := by
  funext k d
  apply propext
  constructor
  · rintro ⟨q,l,w⟩
    exact (votes_ok b.book).down (show p ≤ q from (H.through D _ _ _).mpr l) w
  exact fun w => ⟨p,H.refl _ _,w⟩

variable (eq : (D (Order.succ i)).accepts =
    C.stageAccepts H (Order.succ i) (fun q : Cond _ R => q.plan) b)
  (al : C.Aligned H) {words : Idx → Word}
  (cc : Static (Cond _ R) P (C.row (Order.succ i) words))

omit [Preorder P] in
include eq in
theorem manualAccepted (p : Cond _ R) (x : Item J Idx V P)
    (yes : (D (Order.succ i)).accepts x.1 p.plan) :
    Check (C.paths (C.stage (Order.succ i))) (votes b.book p) (raw x).1 := by
  rw [eq] at yes
  rw [← manualVote]
  exact yes.2

include eq al in
theorem manualCombine {p : Cond _ R} {x y : Item J Idx V P}
    (h : Together (C.row (Order.succ i) words) (votes b.book) p (raw x) (raw y)) :
    Combine H D p x y := by
  obtain ⟨z,ok,a,d,e,f⟩ := h
  refine ⟨(pack z.1,z.2),?_,?_,?_,e,f⟩
  · rw [eq,Table.stageAccepts,manualVote]
    simp only [unpack_pack]
    exact ⟨trivial,ok⟩
  · rw [al,al]
    simp only [unpack_pack]
    exact a
  rw [al,al]
  simp only [unpack_pack]
  exact d

include eq al cc in
theorem manualSelector {X : Type*} (a : X → Item J Idx V P) (accept : Cond _ R → X → Prop)
    (down : ∀ p q, q ≤ p → ∀ x, accept p x → accept q x)
    (ok : ∀ p x, accept p x → (D (Order.succ i)).accepts (a x).1 p.plan) :
    ∃ M : Sparse R X, (∀ p, ∀ x ∈ M.output p, accept p x) ∧
      ∀ p x, accept p x → ∃ q ≤ p, ∃ y ∈ M.output q, Combine H D q (a x) (a y) := by
  obtain ⟨M,good,all⟩ := cc.selector (votes_ok b.book) (raw ∘ a) accept down
    (fun p x h => manualAccepted eq p _ (ok p x h))
  refine ⟨M,good,?_⟩
  intro p x h
  obtain ⟨q,le,y,m,co⟩ := all p x h
  exact ⟨q,le,y,m,manualCombine eq al co⟩

end
end Moore.Relative

namespace Moore.Relative
open Set Traces Mixed.Block Iteration.Chart Moore.Successor
open Iteration (Presentation Cond Skeleton Signals Manual DenseFamily Chart)
noncomputable section
universe u
variable {A : Type u} {U Idx V J S : Type} [Preorder U] {T : Template}
  {C : Table T Idx S} {i : O}
  {H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V)}
  {D : O → Signals A (Alphabet J Idx V)}
  {R : Presentation (H.language D) i}
  {b : Manual (Cond _ R) Idx}
  {X Z I : Type} [PartialOrder X] [OrderBot X]
  {a a' c : O} {hc : Ordinal.omega 1 < c} {K : Key} {P : Stage X Z I a a' hc K}

theorem manualPicks (eq : (D (Order.succ i)).accepts =
    C.stageAccepts H (Order.succ i) (fun q : Cond _ R => q.plan) b)
    (al : C.Aligned H) {words : Idx → Word}
    (cc : Static (Cond _ R) U (C.row (Order.succ i) words))
    (W : Chart (H.language D) i P) (E : DenseFamily A (Alphabet J Idx V) U) :
    Nonempty (Picks W R E) := by
  let f := fun x : Answer A (Alphabet J Idx V) X Z I U =>
    ((x.recd.data (Order.succ i)).block,x.aux)
  have good (r) (p : Cond _ R) (x) (m : W.Accept E r p x) : (D (Order.succ i)).accepts (f x).1 p.plan := by
    have yes := Accept.allowed W E r p x m
    rcases yes with (nil|e)|⟨q,⟨z,hz,l⟩,hq⟩
    · change (D (Order.succ i)).accepts (x.recd.data (Order.succ i)).block _
      rw [nil]
      exact (D _).nil _
    · exact (singleton_ne_empty _ e).elim
    · obtain rfl := mem_singleton_iff.mp hz
      rw [eq] at hq ⊢
      exact C.stageAccepts_down H _ _ b l hq
  choose M g h using fun r => manualSelector eq al cc f (W.Accept E r)
    (fun p q l x => Accept.down W E r x l) (good r)
  refine ⟨⟨M,g,?_⟩⟩
  intro r p x m
  obtain ⟨q,l,y,my,z,hz⟩ := h r p x m
  exact ⟨q,l,y,my,z.1,z.2,hz⟩

end
end Moore.Relative
