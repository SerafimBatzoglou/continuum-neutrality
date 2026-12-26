import PaperII.HighSecondJob

/-! # Extending the representative after a dense answer

On a branch tree keep the tail of the longest requested tip. On a
specialization tree choose an immediate successor outside the finitely
many new marks. The temporary colors prevent the dense answer from
introducing a forbidden color anywhere earlier on that path.
-/
namespace PaperII.HighSecond
open Moore.Branches Set
open scoped Classical
noncomputable section
variable {X : Type}

namespace Job

def obey (u v p n : Twig) : Mark → Prop
  | .bit => True
  | .branch y => y.len ≤ p.len ∧ ∀ i, u.len ≤ i → i < y.len → y.val i = p.val i
  | .paint y _ => y.len < n.len ∧ (v.len < y.len → y.val v.len ≠ n.val v.len)

theorem keep {u v p n : Twig} {a b : Mark} {j : Job}
    (l : u.Same p) (k : v.Same n) (h : ready u v j) (g : points p n j a)
    (ok : Mark.link (probe u v j) b) (fine : obey u v p n b) : Mark.link a b := by
  cases j with
  | fixed x =>
    obtain rfl := (show x = a from g)
    exact ok
  | follow x =>
    cases a <;> simp only [points] at g
    cases b <;> simp only [Mark.link,probe,obey,ready] at h ok fine ⊢
    rename_i y z
    apply Or.inr
    rcases ok with yz|zy
    · refine Twig.Same.trans (y := x.patch p) ⟨fine.1,?_⟩ g
      intro i hi
      rcases lt_or_ge i u.len with a|a
      · exact ((yz.2 _ a).symm.trans ((Twig.patch_down x l).2 _ a))
      exact (fine.2 _ a hi).trans (Twig.patch_high x (h.1.trans a) (hi.trans_le fine.1)).symm
    exact zy.trans ((Twig.patch_down x l).trans g)
  | avoid x d =>
    cases a <;> simp only [points] at g
    cases b <;> simp only [Mark.link,probe,obey,ready] at h ok fine ⊢
    rename_i y e z c
    have lt := fine.1.trans g.2.2
    refine ⟨fun eq => (lt.ne (congrArg Twig.len eq.symm)).elim,?_⟩
    intro eq comp
    have zy : z.Same y := comp.elim (fun e => (lt.not_ge e.1).elim) id
    rcases lt_or_ge v.len z.len with low|high
    · have zn : z.val v.len = n.val v.len :=
        (zy.2 _ low).trans (((g.2.1.2 _ (low.trans fine.1)).symm).trans
          (Twig.patch_high x h.1 (low.trans fine.1)))
      exact (fine.2 low zn).elim
    have zv : z.Same (x.patch v) :=
      zy.of_top ((Twig.patch_down x k).trans g.2.1) high
    have ghost := ok.2 (g.1.trans eq) (Or.inr (zv.trans (Twig.same_next _ _)))
    have gt : z.len < ((x.patch v).next d).len := high.trans_lt (Order.lt_succ _)
    exact (gt.ne (congrArg Twig.len ghost.symm)).elim

end Job

namespace Twig
variable {p r : Twig}

/-- The local choice at one preparation coordinate. -/
theorem align (l : p.Near r) (s t : Finset Twig)
    (pos : ∀ y ∈ s, y.Near r) (neg : ∀ z ∈ t, z.Near r)
    (chain : ∀ x ∈ s, ∀ y ∈ s, x.Same y ∨ y.Same x)
    (disjoint : s.Nonempty → ¬ t.Nonempty) :
    ∃ q, p.Same q ∧ r.Near q ∧ q.len = Order.succ r.len ∧
      (∀ y ∈ s, y.len ≤ q.len ∧ ∀ i, p.len ≤ i → i < y.len → y.val i = q.val i) ∧
      (∀ z ∈ t, z.len < q.len ∧ (p.len < z.len → z.val p.len ≠ q.val p.len)) := by
  by_cases yes : s.Nonempty
  · obtain ⟨y,m,max⟩ := s.exists_max_image len yes
    let z := r.next 0
    let w := y.patch z
    let q := p.patch w
    have wz : w.Near z := patch_near ((pos _ m).trans (same_next _ _).near)
    have len : q.len = Order.succ r.len := rfl
    have rw' : r.Near w := (same_next _ _).near.of_top wz (Order.le_succ _)
    have pw := l.trans rw'
    have qw : q.Near w := patch_near pw
    refine ⟨q,patch_low pw.1,rw'.of_top qw (Order.le_succ _),len,?_,?_⟩
    · intro a ha
      have ay : a.Same y := (chain a ha y m).elim id
        (fun e => (e.eq (max a ha)) ▸ Same.refl _)
      have aw := ay.trans (patch_low (y := z) ((pos _ m).1.trans (Order.le_succ _)))
      exact ⟨aw.1,fun i low h => (aw.2 i h).trans (patch_high p low (h.trans_le aw.1)).symm⟩
    exact fun z hz => (disjoint yes ⟨z,hz⟩).elim
  obtain ⟨n,fresh⟩ := Infinite.exists_notMem_finset (t.image (fun z => z.val p.len))
  let z := (r.next 0).take (Order.succ r.len)
  let w := make (Order.succ r.len) (fun i => if i = p.len then n else z.val i)
  have rw' : r.Near w := by
    refine ⟨Order.le_succ _,(finite_singleton p.len).subset ?_⟩
    rintro i ⟨h,e⟩
    by_contra ne
    apply e
    have lt := h.trans_le (Order.le_succ _)
    rw [show w.val i = _ from make_val _ lt,ite_eq_right (show i ≠ p.len from ne)]
    exact ((same_next r 0).2 i h).trans (make_val _ lt).symm
  have pw := l.trans rw'
  have qw := patch_near pw
  refine ⟨p.patch w,patch_low pw.1,rw'.of_top qw (Order.le_succ _),rfl,
    fun a ha => (yes ⟨a,ha⟩).elim,?_⟩
  intro a ha
  refine ⟨(neg a ha).1.trans_lt (Order.lt_succ _),?_⟩
  intro _ e
  have lt : p.len < w.len := l.1.trans_lt (Order.lt_succ _)
  have val : w.val p.len = n := by rw [show w.val p.len = _ from make_val _ lt,ite_eq_left rfl]
  apply fresh
  rw [← val,← patch_high p le_rfl lt,← e]
  exact Finset.mem_image_of_mem _ ha

end Twig

def Answered (p q : State X) (t : Board X) :=
  ∀ a ∈ t.data, Job.obey (p (a.1,a.2.1)) (p (a.1,!a.2.1)) (q (a.1,a.2.1)) (q (a.1,!a.2.1)) a.2.2

namespace Board

theorem align {p r : State X} (l : Extend p r) (t : Board X) (ok : ∀ a ∈ t.data, Seen r a)
    (b : Finset X) (incl : t.sites ⊆ b) :
    ∃ q : State X, Exact p q ∧ Extend r q ∧ Answered p q t ∧
      (∀ i, i.1 ∈ b → (q i).len = Order.succ (r i).len) ∧
      ∀ i, i.1 ∉ b → (q i).len = (r i).len := by
  let pos (i : X × Bool) := {x : Twig | (i.1,i.2,Mark.branch x) ∈ t.data}
  let neg (i : X × Bool) := {x : Twig | ∃ n, (i.1,!i.2,Mark.paint x n) ∈ t.data}
  have fp (i) : (pos i).Finite :=
    t.data.finite_toSet.preimage (f := fun x => (i.1,i.2,Mark.branch x))
      (fun _ _ _ _ e => by simpa using e)
  have fn (i) : (neg i).Finite := by
    have fin := t.data.finite_toSet.preimage
      (f := fun y : Twig × ℕ => (i.1,!i.2,Mark.paint y.1 y.2)) (by
        intro a _ c _ e
        exact Prod.ext (show a.1 = c.1 ∧ a.2 = c.2 by simpa using e).1
          (show a.1 = c.1 ∧ a.2 = c.2 by simpa using e).2)
    exact (fin.image Prod.fst).subset fun x ⟨n,m⟩ => ⟨(x,n),m,rfl⟩
  have one (i : X × Bool) := Twig.align (l i) (fp i).toFinset (fn i).toFinset
    (fun x m => ok _ ((fp i).mem_toFinset.mp m))
    (by
      intro x m
      obtain ⟨n,h⟩ := (fn i).mem_toFinset.mp m
      have e := ok _ h
      simpa [Seen,Mark.seen] using e)
    (fun _ m _ n => (t.valid _ ((fp i).mem_toFinset.mp m) _ ((fp i).mem_toFinset.mp n) rfl).2)
    (by
      rintro ⟨x,m⟩ ⟨y,h⟩
      obtain ⟨n,k⟩ := (fn i).mem_toFinset.mp h
      have e : i.2 = !i.2 := (t.valid _ ((fp i).mem_toFinset.mp m) _ k rfl).1
      cases z : i.2 <;> simp [z] at e)
  choose w g k h u a using one
  let q (i : X × Bool) := if i.1 ∈ b then w i else (p i).patch (r i)
  have eq (i : X × Bool) (m : i.1 ∈ b) : q i = w i := ite_eq_left m
  refine ⟨q,?_,?_,?_,fun i m => (congrArg Twig.len (eq i m)).trans (h i),
    fun i m => by rw [show q i = (p i).patch (r i) from ite_eq_right m]; rfl⟩
  · intro i
    unfold q
    split
    · exact g i
    exact Twig.patch_low (l i).1
  · intro i
    unfold q
    split
    · exact k i
    exact (Twig.Near.refl _).of_top (Twig.patch_near (l i)) le_rfl
  rintro ⟨x,d,j⟩ m
  have bx : x ∈ b := incl (Packet.admits m)
  simp only [eq (x,d) bx,eq (x,!d) bx]
  cases j with
  | bit => trivial
  | branch y => exact u (x,d) y ((fp _).mem_toFinset.mpr m)
  | paint y n =>
    exact a (x,!d) y ((fn _).mem_toFinset.mpr ⟨n,by simpa using m⟩)

end Board
end
end PaperII.HighSecond
