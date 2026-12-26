import PaperII.HighPathWidth

/-!
# A relative chain condition implies relative properness

No chain condition is imposed on the lower order. For a maximal
antichain in a dense set, first reduce its possible upper labels to
a countable set locally, then use genericity once more for a single
label. Antichain uniqueness recovers the original dense witness.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

open Moore.Iteration.Skolem (Often)
open Mix (Name)
variable {U : Mix.System P X}

def CC (U : Mix.System P X) :=
  ∀ A : Family P X, Down A → (∀ q x y, A q x → A q y → ∀ z,
    (U.le z x).atCond q → (U.le z y).atCond q → x = y) → ∀ p, ¬ Large A p

abbrev Duo (P X : Type) [Preorder P] := P × Name P X

def agrees (U : Mix.System P X) (x y : Duo P X) :=
  ∃ z, (Named.block U).order.le z x ∧ (Named.block U).order.le z y

def Ant (U : Mix.System P X) (B : Set (Duo P X)) :=
  ∀ x ∈ B, ∀ y ∈ B, agrees U x y → x = y

theorem maximize (U : Mix.System P X) (D : Set (Duo P X)) :
    ∃ B ⊆ D, Ant U B ∧ ∀ x ∈ D, ∃ y ∈ B, agrees U x y := by
  let S := {B | B ⊆ D ∧ Ant U B}
  have bound (c : Set (Set (Duo P X))) (k : c ⊆ S)
      (l : IsChain (· ⊆ ·) c) :
      ∃ b ∈ S, ∀ s ∈ c, s ⊆ b := by
    refine ⟨⋃₀ c,⟨sUnion_subset fun s m => (k m).1,?_⟩,fun _ => subset_sUnion_of_mem⟩
    intro x a y b e
    obtain ⟨s,m,u⟩ := mem_sUnion.mp a
    obtain ⟨t,n,v⟩ := mem_sUnion.mp b
    rcases l.total m n with h|h
    · exact (k n).2 x (h u) y v e
    exact (k m).2 x u y (h v) e
  obtain ⟨B,⟨a,b⟩,c⟩ := zorn_subset S bound
  refine ⟨B,a,b,?_⟩
  intro x d
  by_contra! bad
  have h : Ant U (insert x B) := by
    rintro u (rfl|su) v (rfl|sv) g
    · rfl
    · exact (bad _ sv g).elim
    · obtain ⟨w,l,k⟩ := g
      exact (bad _ su ⟨w,k,l⟩).elim
    exact b _ su _ sv g
  have m : x ∈ B := c ⟨insert_subset d a,h⟩ (subset_insert _ _) (mem_insert _ _)
  exact bad _ m ⟨x,(Named.block U).order.le_refl _,(Named.block U).order.le_refl _⟩

def chosen (B : Set (Duo P X)) (p : P) (x : X) :=
  ∃ y ∈ B, p ≤ y.1 ∧ (y.2.val x).atCond p

theorem chosen_down (B : Set (Duo P X)) : Down (chosen B) := by
  rintro p q x l ⟨y,m,n,a⟩
  exact ⟨y,m,l.trans n,Value.down _ l a⟩

theorem pure {p : P} {y : Duo P X} {x z : X}
    (l : p ≤ y.1) (a : (y.2.val x).atCond p) (k : (U.le z x).atCond p) :
    (Named.block U).order.le (p,Name.pure z) y := by
  refine ⟨l,?_⟩
  intro r d u v m n
  cases (show z = u from m)
  cases y.2.single _ x v (Value.down _ d a) n
  exact Value.down _ d k

variable {B : Set (Duo P X)}

theorem small (h : Ant U B) (c : CC U) (p : P) : ¬ Large (chosen B) p := by
  apply c _ (chosen_down B) _ p
  rintro q x y ⟨u,m,l,a⟩ ⟨v,n,k,b⟩ z w s
  have e := h _ m _ n ⟨_,pure l a w,pure k b s⟩
  subst v
  exact u.2.single _ _ _ a b

def limited (B : Set (Duo P X)) : Set P :=
  {p | ∃ s : Set X, s.Countable ∧ ∀ q ≤ p, ∀ x, chosen B q x → x ∈ s}

def locate (B : Set (Duo P X)) (x : X) : Set P :=
  {p | chosen B p x ∨ ∀ q ≤ p, ¬ chosen B q x}

theorem locations (B : Set (Duo P X)) (x : X) (p : P) : ∃ q ∈ locate B x, q ≤ p := by
  by_cases e : ∃ q ≤ p, chosen B q x
  · obtain ⟨q,l,d⟩ := e
    exact ⟨q,.inl d,l⟩
  push Not at e
  exact ⟨p,.inr e,le_rfl⟩

abbrev Room (P X : Type) [Preorder P] := Tag P (Duo P X)

def ready (B : Set (Duo P X)) (m : Set (Room P X)) :=
  Tag.before (limited B) ∈ m ∧
  ∀ p, Tag.past p ∈ m → p ∈ limited B →
    ∀ q ≤ p, ∀ x, chosen B q x →
      Tag.before (locate B x) ∈ m ∧
      ∀ r, Tag.past r ∈ m → chosen B r x →
        ∃ y, Tag.next y ∈ m ∧ y ∈ B ∧ r ≤ y.1 ∧ (y.2.val x).atCond r

theorem ready_often (B : Set (Duo P X)) : Often (ready B) := by
  apply (Often.include_one (Tag.before (limited B))).and
  apply visit (show Function.Injective (Tag.past (P := P) (Q := Duo P X)) from
    fun _ _ => Tag.past.inj)
  intro p
  by_cases e : p ∈ limited B
  · obtain ⟨s,c,k⟩ := e
    let F (x : X) (m : Set (Room P X)) :=
      Tag.before (locate B x) ∈ m ∧
      ∀ r, Tag.past r ∈ m → chosen B r x →
        ∃ y, Tag.next y ∈ m ∧ y ∈ B ∧ r ≤ y.1 ∧ (y.2.val x).atCond r
    have h (x) : Often (F x) := by
      apply (Often.include_one (Tag.before (locate B x))).and
      apply visit (show Function.Injective (Tag.past (P := P) (Q := Duo P X)) from
        fun _ _ => Tag.past.inj)
      exact fun r => select Tag.next (fun y => y ∈ B ∧ r ≤ y.1 ∧ (y.2.val x).atCond r)
    exact (Often.indexed (fun _ => s) (fun _ => c) h).mono fun _ b _ q l x a =>
      b x ⟨[],by simp,k q l x a⟩
  exact Often.all fun _ _ b => (e b).elim

theorem good (c : CC U) : (Named.block U).Good := by
  let _ := (Named.block U).order
  have h := visit (show Function.Injective
      (Tag.after (P := P) (Q := Duo P X)) from fun _ _ => Tag.after.inj)
    fun D => ready_often (maximize U D).choose
  refine h.mono ?_
  intro m a p g y _ l
  refine ⟨(p,y.2),rfl,(Named.block U).same l _,?_⟩
  intro D k d z o
  let B := (maximize U D).choose
  obtain ⟨sub,ant,pre⟩ := (maximize U D).choose_spec
  obtain ⟨j,b⟩ := a D k
  obtain ⟨w,wd,le⟩ := d z
  obtain ⟨r,rb,u,s,t⟩ := pre w wd
  obtain ⟨r',j',x',v⟩ := r.2.total u.1
  have rp : r' ≤ p := j'.trans ((s.trans (le.trans o)).1)
  have hit : chosen B r' x' := ⟨r,rb,j'.trans t.1,v⟩
  have dense (y : P) : ∃ q ∈ limited B, q ≤ y := by
    obtain ⟨q,n,b⟩ := bounded (small ant c y)
    exact ⟨q,b,n⟩
  obtain ⟨m',s',c',v',i',v''⟩ := g _ j dense r' rp
  obtain ⟨lo,ch⟩ := b _ s' c' _ v'' _ (chosen_down _ i' hit)
  obtain ⟨h',g',c'',z',a',u'⟩ := g _ lo (locations B x') v' (i'.trans rp)
  have ok := c''.resolve_right fun bad =>
    bad _ u' (chosen_down _ (a'.trans i') hit)
  obtain ⟨y',mem,yb,yy,yes⟩ := ch _ g' ok
  have eq := ant r rb y' yb ⟨_,pure ((a'.trans i').trans (j'.trans t.1))
    (Value.down _ (a'.trans i') v) (U.refl _ _),
    pure (u'.trans yy) (Value.down _ u' yes) (U.refl _ _)⟩
  subst y'
  exact ⟨r,mem,sub rb,u,s.trans le,t⟩

end Forest

end
end PaperII.HighPath
