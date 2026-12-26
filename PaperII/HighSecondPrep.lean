import PaperII.HighSecondRequest

/-! # The countably closed preparation and its exact fusion

The auxiliary order numbers histories. On the other coordinates a
condition bounds countably many trees by representatives modulo finite
changes. Densely many representatives of an extension agree literally
with a given earlier choice. This stronger form of extension is used
throughout the fusion.
-/
namespace PaperII.HighSecond
open Moore.Branches Set
open scoped Classical
noncomputable section
variable {X Y : Type} [Preorder Y]

structure Prep (X Y : Type) where
  aux : Y
  tree : State X
  support : {i | first < (tree i).len}.Countable

namespace Prep

instance : Preorder (Prep X Y) where
  le p q := p.aux ≤ q.aux ∧ Extend q.tree p.tree
  le_refl _ := ⟨le_rfl,fun _ => Twig.Near.refl _⟩
  le_trans _ _ _ h l := ⟨h.1.trans l.1,fun i => (l.2 i).trans (h.2 i)⟩

instance [OrderTop Y] : OrderTop (Prep X Y) where
  top := ⟨⊤,fun _ => Twig.root,by simp [Twig.root,Twig.make]⟩
  le_top _ := ⟨le_top,fun _ => (Twig.root_same _).near⟩

def Sees (p : Prep X Y) (b : Finset (X × Bool)) (s : Board X) :=
  s.pins ⊆ b ∧ ∀ a ∈ s.data, Seen p.tree a

theorem Sees.down {p q : Prep X Y} {b : Finset (X × Bool)} {s : Board X}
    (h : Sees p b s) (l : q ≤ p) : Sees q b s :=
  ⟨h.1,fun _ m => Seen.lower l.2 (h.2 _ m)⟩

theorem grow (p : Prep X Y) (b : Finset X) (j : Level) :
    ∃ r ≤ p, Exact p.tree r.tree ∧
      ∀ i, i.1 ∈ b → (p.tree i).len < (r.tree i).len ∧ j < (r.tree i).len := by
  let u := fun i => if i.1 ∈ b then
      (p.tree i).take (Order.succ (max j (p.tree i).len)) else p.tree i
  have cnt : {i | first < (u i).len}.Countable := by
    refine (p.support.union (b.countable_toSet.prod (countable_univ (α := Bool)))).mono ?_
    intro i h
    by_cases a : i.1 ∈ b
    · exact Or.inr ⟨a,mem_univ _⟩
    exact Or.inl (by simpa [u,a] using h)
  let r : Prep X Y := ⟨p.aux,u,cnt⟩
  have ex : Exact p.tree r.tree := by
    intro i
    change (p.tree i).Same (u i)
    unfold u
    split
    · exact Twig.take_ext ((le_max_right _ _).trans (Order.le_succ _))
    exact Twig.Same.refl _
  refine ⟨r,⟨le_rfl,ex.extend⟩,ex,?_⟩
  intro i m
  change (p.tree i).len < (u i).len ∧ j < (u i).len
  rw [show u i = _ from ite_eq_left m]
  exact ⟨(le_max_right _ _).trans_lt (Order.lt_succ _),
    (le_max_left _ _).trans_lt (Order.lt_succ _)⟩

theorem reply {p r : Prep X Y} {s : Board X} {b : Finset (X × Bool)}
    (l : r ≤ p) (ok : Sees r b s) :
    ∃ q ≤ r, Exact p.tree q.tree ∧ Answered p.tree q.tree s := by
  have incl : s.sites ⊆ b.image Prod.fst := by
    intro x hx
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,ok.1 (Packet.pin m),rfl⟩
  obtain ⟨z,u,v,h,_,e⟩ := Board.align l.2 s ok.2 _ incl
  have count : {i | first < (z i).len}.Countable := by
    refine (r.support.union ((b.image Prod.fst).countable_toSet.prod
      (countable_univ (α := Bool)))).mono ?_
    intro i hi
    by_cases a : i.1 ∈ b.image Prod.fst
    · exact Or.inr ⟨a,mem_univ _⟩
    exact Or.inl ((show first < (z i).len from hi).trans_eq (e i a))
  exact ⟨⟨r.aux,z,count⟩,⟨le_rfl,v⟩,u,h⟩

/-- Exact limits are pointwise unions, also away from the board. -/
theorem union (x : ℕ → Twig) (inc : ∀ k l, k ≤ l → (x k).Same (x l)) :
    ∃ y : Twig, (∀ k, (x k).Same y) ∧ ∀ i, (∀ k, (x k).len ≤ i) → y.len ≤ i := by
  let S := {i | ∀ k, (x k).len ≤ i}
  have ne : S.Nonempty := by
    obtain ⟨i,h⟩ := exists_strict_bound (countable_range (fun k => (x k).len))
    exact ⟨i,fun k => (h _ (mem_range_self k)).le⟩
  obtain ⟨i,hi,min⟩ := wellFounded_lt.has_min S ne
  let val (j : Level) := if h : ∃ k, j < (x k).len then (x h.choose).val j else 0
  refine ⟨Twig.make i val,?_,fun j f => le_of_not_gt (min j f)⟩
  intro k
  refine ⟨hi k,?_⟩
  intro j hj
  have h : ∃ n, j < (x n).len := ⟨k,hj⟩
  rw [Twig.make_val _ (hj.trans_le (hi k))]
  unfold val
  rw [dite_eq_left h]
  rcases le_total k h.choose with l|l
  · exact (inc _ _ l).2 _ hj
  exact ((inc _ _ l).2 _ h.choose_spec).symm

def Closed (Y : Type) [Preorder Y] := ∀ y : ℕ → Y, Antitone y → ∃ z, ∀ i, z ≤ y i

theorem fuse (closed : Closed Y) {δ : Level} (lim : Order.IsSuccLimit δ)
    {p : ℕ → Prep X Y} (l : Antitone p) (inc : ∀ k n, k ≤ n → Exact (p k).tree (p n).tree)
    {b : Finset (X × Bool)}
    (low : ∀ i, i.1 ∈ b.image Prod.fst → ∀ k, ((p k).tree i).len < δ)
    (full : ∀ i, i.1 ∈ b.image Prod.fst → ∀ j < δ, ∃ k, j ≤ ((p k).tree i).len) :
    ∃ q, (∀ k, q ≤ p k) ∧ Fusion (fun k => (p k).tree) b q.tree δ := by
  obtain ⟨z,u⟩ := closed (fun k => (p k).aux) (fun _ _ e => (l e).1)
  choose y h least using fun i => union (fun k => (p k).tree i) (fun _ _ e => inc _ _ e i)
  have cnt : {i | first < (y i).len}.Countable := by
    apply (countable_iUnion (fun k => (p k).support)).mono
    intro i a
    by_contra no
    have ub (k) : ((p k).tree i).len ≤ first :=
      le_of_not_gt fun v => no (mem_iUnion.mpr ⟨k,v⟩)
    exact (show first < (y i).len from a).not_ge (least _ _ ub)
  refine ⟨⟨z,y,cnt⟩,fun k => ⟨u k,fun i => (h i k).near⟩,
    lim,inc,fun k i => h i k,?_,low,full⟩
  intro i m
  refine (least i δ (fun k => (low i m k).le)).antisymm (le_of_not_gt ?_)
  intro lt
  obtain ⟨k,a⟩ := full i m _ (lim.succ_lt lt)
  exact (Order.lt_succ _).not_ge (a.trans (h i k).1)

end Prep
end
end PaperII.HighSecond
