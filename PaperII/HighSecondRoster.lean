import PaperII.HighSecondNumbered

/-! # Countably closed numbering of the ground histories -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

structure Roster (Z : Type) where
  data : Set (Level × Z)
  count : data.Countable
  single : ∀ {i x y}, (i,x) ∈ data → (i,y) ∈ data → x = y
  inj : ∀ {i j x}, (i,x) ∈ data → (j,x) ∈ data → i = j

namespace Roster
instance : Preorder (Roster Z) where
  le p q := q.data ⊆ p.data
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans k h

instance : OrderTop (Roster Z) where
  top := ⟨∅,countable_empty,fun e => e.elim,fun e => e.elim⟩
  le_top _ := empty_subset _

theorem size (sz : #Z ≤ 𝔠) : #(Roster Z) ≤ 𝔠 := by
  let f (p : Roster Z) := (⟨p.data,le_aleph0_iff_set_countable.mpr p.count⟩ :
    {s : Set (Level × Z) // #s ≤ ℵ₀})
  have inj : Function.Injective f := by
    rintro ⟨p,_,_,_⟩ ⟨q,_,_,_⟩ h
    have e : p = q := congrArg Subtype.val h
    subst q
    rfl
  exact (mk_le_of_injective inj).trans (countSets aleph0_lt_continuum.le continuum_power_aleph0.le
    (Continuum.Iteration.ListName.prod aleph0_lt_continuum.le
      (level_card.le.trans aleph_one_le_continuum) sz))

theorem closed : Prep.Closed (Roster Z) := by
  intro f h
  let s := ⋃ n, (f n).data
  have pair {a b} (m : a ∈ s) (l : b ∈ s) : ∃ n, a ∈ (f n).data ∧ b ∈ (f n).data := by
    obtain ⟨i,u⟩ := mem_iUnion.mp m
    obtain ⟨j,v⟩ := mem_iUnion.mp l
    exact ⟨max i j,h (le_max_left _ _) u,h (le_max_right _ _) v⟩
  refine ⟨⟨s,countable_iUnion fun n => (f n).count,?_,?_⟩, fun i => subset_iUnion (fun n => (f n).data) i⟩
  · intro i x y a b
    obtain ⟨n,m,l⟩ := pair a b
    exact (f n).single m l
  intro i j x a b
  obtain ⟨n,m,l⟩ := pair a b
  exact (f n).inj m l

theorem new (p : Roster Z) (i : Level) (x : Z)
    (free : ∀ y, (i,y) ∉ p.data) (unused : ∀ j, (j,x) ∉ p.data) :
    ∃ q ≤ p, (i,x) ∈ q.data := by
  refine ⟨⟨insert (i,x) p.data,p.count.insert _,?_,?_⟩,subset_insert _ _,mem_insert _ _⟩
  · intro j y z a b
    rcases a with a|a <;> rcases b with b|b
    · exact ((Prod.mk.inj a).2).trans (Prod.mk.inj b).2.symm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact (free _ b).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      exact (free _ a).elim
    exact p.single a b
  intro j k z a b
  rcases a with a|a <;> rcases b with b|b
  · exact ((Prod.mk.inj a).1).trans (Prod.mk.inj b).1.symm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (unused _ b).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    exact (unused _ a).elim
  exact p.inj a b

theorem number (p : Roster Z) (x : Z) : ∃ q ≤ p, ∃ i, (i,x) ∈ q.data := by
  by_cases h : ∃ i, (i,x) ∈ p.data
  · exact ⟨p,le_rfl,h⟩
  obtain ⟨i,b⟩ := exists_strict_bound (p.count.image Prod.fst)
  obtain ⟨q,l,m⟩ := p.new i x (fun y a => lt_irrefl i (b i ⟨(i,y),a,rfl⟩))
    (fun j a => h ⟨j,a⟩)
  exact ⟨q,l,i,m⟩

theorem assign (large : ℵ₀ < #Z) (p : Roster Z) (i : Level) :
    ∃ q ≤ p, ∃ x, (i,x) ∈ q.data := by
  by_cases h : ∃ x, (i,x) ∈ p.data
  · exact ⟨p,le_rfl,h⟩
  have ex : ∃ x, x ∉ Prod.snd '' p.data := by
    by_contra! a
    have cnt : (univ : Set Z).Countable := (p.count.image Prod.snd).mono fun x _ => a x
    exact large.not_ge (mk_le_aleph0_iff.mpr (countable_univ_iff.mp cnt))
  obtain ⟨x,m⟩ := ex
  obtain ⟨q,l,a⟩ := p.new i x (fun y a => h ⟨y,a⟩) (fun j a => m ⟨(j,x),a,rfl⟩)
  exact ⟨q,l,x,a⟩

theorem fill (large : ℵ₀ < #Z) (p : Roster Z) {s : Set Level} (cnt : s.Countable) :
    ∃ q ≤ p, ∀ i ∈ s, ∃ x, (i,x) ∈ q.data := by
  obtain ⟨b,h⟩ := (cnt.insert first).exists_eq_range (insert_nonempty _ _)
  choose step le m using fun n (q : Roster Z) => assign large q (b n)
  let f : ℕ → Roster Z := Nat.rec p step
  have dec : Antitone f := antitone_nat_of_succ_le (fun n => le n (f n))
  obtain ⟨q,k⟩ := closed f dec
  refine ⟨q,k 0,?_⟩
  intro i mi
  obtain ⟨n,rfl⟩ := h.le (Or.inr mi)
  obtain ⟨x,a⟩ := m n (f n)
  exact ⟨x,k (n+1) a⟩

end Roster
end
end PaperII.HighSecond
