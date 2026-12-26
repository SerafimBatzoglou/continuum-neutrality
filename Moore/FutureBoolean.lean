import Moore.FutureGround
import Continuum.BooleanLaws

/-!
The ground relation bound for a fixed auxiliary product is equivalent
to a regular-open inequality for every Boolean-valued subset. The
inequality forces each antichain to be covered by some countable
ground set, with the covering set allowed to vary below a condition.
-/
namespace Moore.Iteration.Future
open Traces Set
open Continuum (Value)
open Continuum.Value (all_at some_at)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i : O} {U P : Type} [Preorder U] [Preorder P]

def anti (a : U → Value P) : Value P :=
  ⨅ x, ⨅ y, ⨅ _ : x ≠ y, ⨅ _ : Continuum.Compatible x y, (a x ⊓ a y).no

def small (a : U → Value P) : Value P :=
  ⨆ s : {s : Set U // s.Countable}, ⨅ x : U, ⨅ _ : x ∉ s.val, (a x).no

def ForceBound (P U : Type) [Preorder P] [Preorder U] : Prop :=
  ∀ a : U → Value P, anti a ≤ small a

theorem anti_at (a : U → Value P) (p : P) :
    (anti a).atCond p ↔ ∀ q ≤ p, ∀ x y, (a x).atCond q → (a y).atCond q →
      Continuum.Compatible x y → x = y := by
  simp only [anti,all_at]
  constructor
  · intro h q l x y hx hy c
    by_contra ne
    exact h x y ne c q l ⟨hx,hy⟩
  · intro h x y ne c q l m
    exact ne (h q l x y m.1 m.2 c)

omit [Preorder U] in
theorem small_at (a : U → Value P) (p : P) :
    (small a).atCond p ↔ ∀ q ≤ p, ∃ r ≤ q,
      {x | ∃ s ≤ r, (a x).atCond s}.Countable := by
  rw [small,some_at]
  constructor
  · intro h q l
    obtain ⟨r,le,s,ok⟩ := h q l
    simp only [all_at] at ok
    refine ⟨r,le,s.property.mono ?_⟩
    rintro x ⟨t,e,ht⟩
    exact by_contra (fun n => ok x n t e ht)
  · intro h q l
    obtain ⟨r,le,count⟩ := h q l
    refine ⟨r,le,⟨_,count⟩,?_⟩
    simp only [all_at]
    exact fun x n t e ht => n ⟨t,e,ht⟩

variable (R : Presentation F i)

def decisions (a : U → Value (Cond F R)) (p : Cond F R) : Relation A L U :=
  {v | ∃ q ≤ p, v.1 = q.plan ∧ (a v.2).atCond q}

theorem decisions_sound {a : U → Value (Cond F R)} {p : Cond F R}
    (h : (anti a).atCond p) : Sound F i (decisions R a p) := by
  constructor
  · rintro u x ⟨q,_,eq,_⟩
    exact (show u = q.plan from eq).symm ▸ q.good
  · rintro u x ⟨q,qp,rfl,hx⟩ v y ⟨s,_,rfl,hy⟩ c
    obtain ⟨t,tq,ts⟩ := compatible_iff.mpr c
    exact (anti_at a p).mp h t (tq.trans qp) x y ((a x).down tq hx) ((a y).down ts hy)

theorem force_of_bounded (b : Bounded F i U) : ForceBound (Cond F R) U := by
  intro a p h
  apply (small_at ..).mpr
  intro q l
  obtain ⟨t,ht,tq,count⟩ := b _ (decisions_sound R h) _ q.good
  obtain ⟨r,rfl⟩ := R.cover ht
  refine ⟨r,tq,(show (possible F i (decisions R a p) r.plan).Countable from count).mono ?_⟩
  rintro x ⟨s,sr,hx⟩
  exact ⟨s.plan,⟨s,sr.trans ((show r ≤ q from tq).trans l),rfl,hx⟩,
    s.plan,s.good,sr,through_self F i _⟩

def readRelation (M : Relation A L U) (x : U) : Value (Cond F R) :=
  readSet {p | (p.plan,x) ∈ M}

theorem anti_read {M : Relation A L U} (h : Sound F i M) (p : Cond F R) :
    (anti (readRelation R M)).atCond p := by
  apply (anti_at ..).mpr
  intro q _ x y hx hy
  obtain ⟨s,sq,u,hu,su⟩ := hx q le_rfl
  obtain ⟨t,ts,v,hv,tv⟩ := hy s sq
  exact h.anti _ _ hu _ _ hv (compatible_iff.mp ⟨t,ts.trans su,tv⟩)

theorem bounded_of_force (b : ForceBound (Cond F R) U) : Bounded F i U := by
  intro M ok q hq
  obtain ⟨p,rfl⟩ := R.cover hq
  obtain ⟨r,rp,count⟩ := (small_at ..).mp (b _ p (anti_read R ok p)) p le_rfl
  refine ⟨r.plan,r.good,rp,count.mono ?_⟩
  rintro x ⟨u,hu,t,ht,tr,tu⟩
  obtain ⟨s,rfl⟩ := R.cover ht
  obtain ⟨v,rfl⟩ := R.cover (ok.good _ _ hu)
  exact ⟨s,tr,fun a l => ⟨a,le_rfl,v,hu,l.trans tu⟩⟩

theorem bounded_iff : Bounded F i U ↔ ForceBound (Cond F R) U :=
  ⟨force_of_bounded R,bounded_of_force R⟩

variable {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O}

theorem keeps_iff : Keeps C time F i ↔ ∀ u : Mixed.Block.Bundle S Idx,
    u.Unused time i → ForceBound (Cond F R) (C.product u) :=
  ⟨fun h u hu => force_of_bounded R (h u hu),
    fun h u hu => bounded_of_force R (h u hu)⟩

end
end Moore.Iteration.Future
