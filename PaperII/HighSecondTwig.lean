import PaperII.HighSecondInduction

/-! # Countable tree levels from finite changes

A preparation condition stores one representative sequence per active
tree. At height α it fixes the entire orbit of the sequence under finite
changes. Sequence equality is literal. The order on preparations will
instead identify representatives differing at finitely many entries.
-/
namespace PaperII.HighSecond
open Moore.Branches Set
open scoped Classical
noncomputable section

def first : Level := Ordinal.ToType.mk ⟨0,Ordinal.omega_pos 1⟩
theorem first_le (i : Level) : first ≤ i :=
  Ordinal.ToType.mk.symm.le_iff_le.mp (show first.toOrd.val ≤ i.toOrd.val by
    simp [first,Ordinal.ToType.toOrd])

scoped instance levelNoMax : NoMaxOrder Level where
  exists_gt i := by
    obtain ⟨j,h⟩ := exists_strict_bound (countable_singleton i)
    exact ⟨j,h i (mem_singleton _)⟩

structure Twig where
  len : Level
  val : Level → ℕ
  outside : ∀ i, len ≤ i → val i = 0

namespace Twig
variable {x y z : Twig} {i : Level}

def Same (x y : Twig) : Prop :=
  x.len ≤ y.len ∧ ∀ i < x.len, x.val i = y.val i

def Near (x y : Twig) : Prop :=
  x.len ≤ y.len ∧ {i | i < x.len ∧ x.val i ≠ y.val i}.Finite

theorem Same.refl (x : Twig) : x.Same x := ⟨le_rfl,fun _ _ => rfl⟩
theorem Same.trans (h : x.Same y) (k : y.Same z) : x.Same z :=
  ⟨h.1.trans k.1,fun _ hi => (h.2 _ hi).trans (k.2 _ (hi.trans_le h.1))⟩
theorem Same.near (h : x.Same y) : x.Near y :=
  ⟨h.1,finite_empty.subset fun _ e => (e.2 (h.2 _ e.1)).elim⟩
theorem Near.refl (x : Twig) : x.Near x := (Same.refl _).near
theorem Near.trans (h : x.Near y) (k : y.Near z) : x.Near z := by
  refine ⟨h.1.trans k.1,(h.2.union k.2).subset ?_⟩
  intro j hj
  by_cases e : x.val j = y.val j
  · exact Or.inr ⟨hj.1.trans_le h.1,fun n => hj.2 (e.trans n)⟩
  exact Or.inl ⟨hj.1,e⟩

theorem Same.of_top (h : x.Same z) (k : y.Same z) (l : x.len ≤ y.len) :
    x.Same y := ⟨l,fun _ e => (h.2 _ e).trans (k.2 _ (e.trans_le l)).symm⟩
theorem Near.of_top (h : x.Near z) (k : y.Near z) (l : x.len ≤ y.len) :
    x.Near y := by
  refine ⟨l,(h.2.union k.2).subset ?_⟩
  intro j hj
  by_cases e : x.val j = z.val j
  · exact Or.inr ⟨hj.1.trans_le l,fun n => hj.2 (e.trans n.symm)⟩
  exact Or.inl ⟨hj.1,e⟩

theorem Same.eq (h : x.Same y) (l : y.len ≤ x.len) : x = y := by
  have e : x.len = y.len := h.1.antisymm l
  have v : x.val = y.val := by
    funext i
    rcases lt_or_ge i x.len with a|a
    · exact h.2 i a
    rw [x.outside i a,y.outside i (l.trans a)]
  cases x; cases y
  simp only at e v
  congr

theorem Same.unique (h : x.Same z) (k : y.Same z) (l : x.len = y.len) :
    x = y := (h.of_top k l.le).eq l.ge

def make (i : Level) (f : Level → ℕ) : Twig :=
  ⟨i,fun j => if j < i then f j else 0,fun _ h => ite_eq_right h.not_gt⟩
theorem make_val (f : Level → ℕ) {j : Level} (h : j < i) :
    (make i f).val j = f j := ite_eq_left h
theorem make_self (x : Twig) : make x.len x.val = x :=
  Same.eq ⟨le_rfl,fun _ l => make_val _ l⟩ le_rfl

def root := make first (fun _ => 0)
theorem root_same (x : Twig) : root.Same x :=
  ⟨first_le _,fun _ h => ((first_le _).not_gt h).elim⟩

def take (x : Twig) (i : Level) : Twig := make i x.val
theorem take_same (h : i ≤ x.len) : (x.take i).Same x :=
  ⟨h,fun _ hi => make_val _ hi⟩
theorem take_ext (h : x.len ≤ i) : x.Same (x.take i) :=
  ⟨h,fun _ hi => (make_val _ (hi.trans_le h)).symm⟩

def patch (x y : Twig) := make y.len (fun i => if i < x.len then x.val i else y.val i)
theorem patch_low (h : x.len ≤ y.len) : x.Same (x.patch y) := by
  refine ⟨h,fun i hi => ?_⟩
  rw [patch,make_val _ (hi.trans_le h),ite_eq_left hi]
theorem patch_high (x : Twig) (h : x.len ≤ i) (k : i < y.len) :
    (x.patch y).val i = y.val i := by
  rw [patch,make_val _ k,ite_eq_right h.not_gt]
theorem patch_near (h : x.Near y) : (x.patch y).Near y := by
  refine ⟨le_rfl,h.2.subset ?_⟩
  rintro i ⟨l,e⟩
  rcases lt_or_ge i x.len with k|k
  · exact ⟨k,fun f => e (((patch_low h.1).2 _ k).symm.trans f)⟩
  exact (e (patch_high x k l)).elim
theorem patch_down (x : Twig) (h : y.Same z) : (x.patch y).Same (x.patch z) := by
  refine ⟨h.1,fun j hj => ?_⟩
  change j < y.len at hj
  rw [patch,patch,make_val _ hj,make_val _ (hj.trans_le h.1),h.2 _ hj]

theorem patch_extend {s : Twig} (h : x.Same s) (k : y.len ≤ s.len)
    (e : ∀ j, x.len ≤ j → j < y.len → y.val j = s.val j) : (x.patch y).Same s := by
  refine ⟨k,fun j hj => ?_⟩
  change j < y.len at hj
  rw [patch,make_val _ hj]
  split
  · exact h.2 _ ‹_›
  exact e _ (le_of_not_gt ‹_›) hj

def next (x : Twig) (n : ℕ) :=
  make (Order.succ x.len) (fun i => if i = x.len then n else x.val i)
theorem same_next (x : Twig) (n : ℕ) : x.Same (x.next n) := by
  refine ⟨Order.le_succ _,fun i hi => ?_⟩
  rw [next,make_val _ (hi.trans_le (Order.le_succ _)),ite_eq_right hi.ne]
theorem next_at (x : Twig) (n : ℕ) : (x.next n).val x.len = n := by
  rw [next,make_val _ (Order.lt_succ _),ite_eq_left rfl]
theorem next_near (h : x.Near y) (k : x.len < y.len) (n : ℕ) : (x.next n).Near y := by
  refine ⟨Order.succ_le_of_lt k,(h.2.insert x.len).subset ?_⟩
  rintro i ⟨l,e⟩
  obtain rfl|lt := (Order.lt_succ_iff.mp (show i < Order.succ x.len from l)).eq_or_lt
  · exact Or.inl rfl
  exact Or.inr ⟨lt,fun f => e (((same_next x n).2 _ lt).symm.trans f)⟩


theorem orbit (y : Twig) : {x : Twig | x.Near y}.Countable := by
  let diff (x : Twig) := {p : Level × ℕ | p.1 < x.len ∧ x.val p.1 ≠ y.val p.1 ∧ x.val p.1 = p.2}
  let f (x : Twig) := (x.len,diff x)
  have cnt := (segment_countable y.len).prod
    (countable_ofPred_finite_subset ((initial_countable y.len).prod (countable_univ (α := ℕ))))
  apply MapsTo.countable_of_injOn (f := f) (s := {x : Twig | x.Near y}) _ _ cnt
  · intro x h
    refine ⟨h.1,(h.2.image (fun i => (i,x.val i))).subset ?_,?_⟩
    · exact fun p m => ⟨p.1,⟨m.1,m.2.1⟩,Prod.ext rfl m.2.2⟩
    exact fun p m => ⟨m.1.trans_le h.1,mem_univ _⟩
  intro x _ z _ e
  obtain ⟨l,d⟩ := Prod.mk.inj e
  refine Same.eq ⟨l.le,?_⟩ l.ge
  intro j hj
  by_cases k : x.val j = y.val j
  · by_contra bad
    have m : (j,z.val j) ∈ diff z := ⟨hj.trans_le l.le,fun t => bad (k.trans t.symm),rfl⟩
    exact bad (d.symm ▸ m : (j,z.val j) ∈ diff x).2.2
  have m : (j,x.val j) ∈ diff x := ⟨hj,k,rfl⟩
  exact (d ▸ m : (j,x.val j) ∈ diff z).2.2.symm

theorem short_patch (h : x.Near y) (l : y.len ≤ x.len) (lim : Order.IsSuccLimit y.len) :
    ∃ a : Twig, a.Near y ∧ a.len < y.len ∧ a.patch y = x := by
  have ne : first < y.len := lt_of_le_of_ne (first_le _) (fun e =>
    lim.not_isMin (e ▸ (show IsMin first from fun _ _ => first_le _)))
  obtain ⟨i,lt,gt⟩ : ∃ i < y.len, ∀ j, j < x.len → x.val j ≠ y.val j → j < i := by
    by_cases e : h.2.toFinset.Nonempty
    · obtain ⟨j,m,b⟩ := h.2.toFinset.exists_max_image id e
      have low := (h.2.mem_toFinset.mp m).1.trans_le h.1
      exact ⟨Order.succ j,lim.succ_lt low,fun k hk n =>
        (show k ≤ j from b _ (h.2.mem_toFinset.mpr ⟨hk,n⟩)).trans_lt (Order.lt_succ _)⟩
    exact ⟨first,ne,fun j hj n => (e ⟨j,h.2.mem_toFinset.mpr ⟨hj,n⟩⟩).elim⟩
  have ax := take_same (x := x) (lt.le.trans l)
  refine ⟨x.take i,ax.near.trans h,lt,(patch_extend ax l ?_).eq h.1⟩
  intro j ij hj
  exact Eq.symm (by_contra fun n => (gt _ (hj.trans_le l) n).not_ge ij)

end Twig
end
end PaperII.HighSecond
