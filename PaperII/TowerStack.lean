import PaperII.TowerStep
/-! # Countable histories for the common lift theorem -/
namespace PaperII.Towers
open Set Moore.Iteration.Skolem
open scoped Classical
noncomputable section
variable {X : Type} {ok : Set X → Prop} {K : Knows X}

def sectionOf (a : Family X) (i j : Set X) := {u ∈ a | i ≤ u ∧ u < j}

/-- The second field is additional information required to be in
every model added by a later extension. -/
structure Stack (ok : Set X → Prop) (K : Knows X) where
  rows : Family X
  seen : Set X
  cnt : rows.Countable
  small : seen.Countable
  good : ∀ m ∈ rows, m.Countable ∧ ok m
  chain : IsChain (· < ·) rows
  least : ∀ a ⊆ rows, a.Nonempty → ∃ i ∈ a, ∀ j ∈ a, i ≤ j
  knows : ∀ i ∈ rows, ∀ j ∈ rows, ∀ k ∈ rows, i ≤ j → j ≤ k → K (sectionOf rows i j) k

namespace Stack
variable {u v w : Stack ok K}

structure Before (u v : Stack ok K) : Prop where
  sub : u.rows ⊆ v.rows
  info : u.seen ⊆ v.seen
  earlier : ∀ m ∈ v.rows, m ∉ u.rows → ∀ n ∈ u.rows, n < m
  has : ∀ m ∈ v.rows, m ∉ u.rows → u.seen ⊆ m

instance : Preorder (Stack ok K) where
  le := Before
  le_refl _ := ⟨Subset.rfl,Subset.rfl,fun _ a b => (b a).elim,fun _ a b => (b a).elim⟩
  le_trans u v w h e := by
    refine ⟨h.sub.trans e.sub,h.info.trans e.info,?_,?_⟩
    · intro m j d n k
      by_cases a : m ∈ v.rows
      · exact h.earlier m a d n k
      exact e.earlier m j a n (h.sub k)
    intro m j d
    by_cases a : m ∈ v.rows
    · exact h.has m a d
    exact h.info.trans (e.has m j a)

def base (a : Set X) (c : a.Countable) : Stack ok K :=
  ⟨∅,a,countable_empty,c,by simp,by simp,fun s e h => by
    obtain ⟨_,m⟩ := h
    exact (notMem_empty _ (e m)).elim,by simp⟩

instance : Nonempty (Stack ok K) := ⟨base ∅ countable_empty⟩

theorem note (u : Stack ok K) (x : X) : ∃ v ≥ u, x ∈ v.seen := by
  refine ⟨{u with seen := insert x u.seen, small := u.small.insert x},
    ⟨Subset.rfl,subset_insert ..,fun _ a b => (b a).elim,fun _ a b => (b a).elim⟩,mem_insert ..⟩

theorem Before.restrict (l : u ≤ v) (i j : Set X) (t : j ∈ u.rows) :
    sectionOf v.rows i j = sectionOf u.rows i j := by
  have b : Before u v := l
  exact Subset.antisymm (fun n h =>
    ⟨Classical.byContradiction fun d => h.2.2.asymm (b.earlier n h.1 d _ t),h.2⟩)
    fun _ h => ⟨b.sub h.1,h.2⟩

theorem limit (f : ℕ → Stack ok K) (mon : Monotone f) :
    ∃ w, ∀ n, f n ≤ w := by
  let S := ⋃ n, (f n).rows
  have sub (n) : (f n).rows ⊆ S := subset_iUnion (fun n => (f n).rows) n
  have earlier (n) (m) (h : m ∈ S) (d : m ∉ (f n).rows) :
      (∀ j ∈ (f n).rows, j < m) ∧ (f n).seen ⊆ m := by
    obtain ⟨k,t⟩ := mem_iUnion.mp h
    rcases le_total n k with a|a
    · have b : Before (f n) (f k) := mon a
      exact ⟨b.earlier _ t d,b.has _ t d⟩
    exact (d ((show Before (f k) (f n) from mon a).sub t)).elim
  have together {i j : Set X} (x : i ∈ S) (y : j ∈ S) :
      ∃ n, i ∈ (f n).rows ∧ j ∈ (f n).rows := by
    obtain ⟨a,b⟩ := mem_iUnion.mp x
    obtain ⟨c,d⟩ := mem_iUnion.mp y
    exact ⟨max a c,(show Before _ _ from mon (le_max_left a c)).sub b,
      (show Before _ _ from mon (le_max_right a c)).sub d⟩
  refine ⟨⟨S,⋃ n, (f n).seen,countable_iUnion fun n => (f n).cnt,
    countable_iUnion fun n => (f n).small,?_,?_,?_,?_⟩,fun n =>
      ⟨sub n,subset_iUnion (fun n => (f n).seen) n,fun _ h d => (earlier n _ h d).1,fun _ h d => (earlier n _ h d).2⟩⟩
  · intro m h
    obtain ⟨n,d⟩ := mem_iUnion.mp h
    exact (f n).good _ d
  · intro i x j y
    obtain ⟨n,a,b⟩ := together x y
    exact (f n).chain a b
  · rintro a b ⟨i,e⟩
    obtain ⟨n,d⟩ := mem_iUnion.mp (b e)
    obtain ⟨t,m,l⟩ := (f n).least (a ∩ (f n).rows) inter_subset_right ⟨i,e,d⟩
    refine ⟨t,m.1,?_⟩
    intro j g
    by_cases o : j ∈ (f n).rows
    · exact l _ ⟨g,o⟩
    exact ((earlier n _ (b g) o).1 _ m.2).le
  intro i x j y k z a b
  obtain ⟨n,d⟩ := mem_iUnion.mp z
  have inside (j : Set X) (m : j ∈ S) (l : j ≤ k) : j ∈ (f n).rows :=
    Classical.byContradiction fun r => ((earlier n _ m r).1 _ d).not_ge l
  have eq : sectionOf S i j = sectionOf (f n).rows i j :=
    Subset.antisymm (fun _ h => ⟨inside _ h.1 (h.2.2.le.trans b),h.2⟩) fun _ h => ⟨sub n h.1,h.2⟩
  rw [eq]
  exact (f n).knows i (inside _ x (a.trans b)) j (inside _ y b) k d a b

theorem find {P : Set X → Prop} (h : Often P) : ∃ m, m.Countable ∧ P m := by
  obtain ⟨f,hf⟩ := h
  have b := countable f countable_empty
  exact ⟨_,b,hf _ b (closed_hull f ∅)⟩

theorem after [Uncountable X] (u : Stack ok K) (a : Often ok) (b : Suitable K)
    {P : Set X → Prop} (extra : Often P) :
    ∃ m, P m ∧ ∃ v ≥ u, v.rows = insert m u.rows ∧ m ∉ u.rows := by
  let _ : Countable u.rows := u.cnt.to_subtype
  let need := u.seen ∪ ⋃ m : u.rows, m.val
  have small : need.Countable := u.small.union
    (countable_iUnion fun j => (u.good _ j.property).1)
  obtain ⟨x,_,n⟩ := not_subset.mp (show ¬(univ : Set X) ⊆ need from
    fun l => not_countable_univ (small.mono l))
  have past := Often.count fun i : u.rows => Often.count fun j : u.rows =>
    b (sectionOf u.rows i j) (u.cnt.mono (fun _ h => h.1))
  have tail := Often.count fun i : u.rows =>
    b {m ∈ u.rows | i.val ≤ m} (u.cnt.mono (fun _ h => h.1))
  obtain ⟨m,c,e,g,t,y,z,r,f⟩ := find (extra.and (a.and ((Often.include_set small).and
    ((Often.include_one x).and (past.and (tail.and (b ∅ countable_empty)))))))
  have below (j) (l : j ∈ u.rows) : j < m := by
    have k : j ⊆ need := fun _ a => .inr (mem_iUnion.mpr ⟨⟨j,l⟩,a⟩)
    exact lt_of_le_not_ge (k.trans t) (fun p => n (k (p y)))

  have new : m ∉ u.rows := fun h => lt_irrefl _ (below m h)
  have prev (i j) (l : j ∈ u.rows) :
      sectionOf (insert m u.rows) i j = sectionOf u.rows i j := by
    refine Subset.antisymm (fun k h => ⟨?_,h.2⟩)
      (fun _ h => ⟨.inr h.1,h.2⟩)
    exact (mem_insert_iff.mp h.1).resolve_left fun d => (below _ l).asymm (d ▸ h.2.2)
  refine ⟨m,e,⟨insert m u.rows,u.seen,u.cnt.insert m,u.small,?_,?_,?_,?_⟩,
    ⟨subset_insert ..,Subset.rfl,?_,?_⟩,rfl,new⟩
  · rintro _ (rfl|h)
    · exact ⟨c,g⟩
    exact u.good _ h
  · rintro i (rfl|i₁) j (rfl|j₁) ne
    · exact (ne rfl).elim
    · exact .inr (below _ j₁)
    · exact .inl (below _ i₁)
    exact u.chain i₁ j₁ ne
  · intro s h k
    by_cases l : (s ∩ u.rows).Nonempty
    · obtain ⟨i,hi,low⟩ := u.least _ inter_subset_right l
      refine ⟨i,hi.1,?_⟩
      intro j w
      rcases h w with rfl|w'
      · exact (below _ hi.2).le
      exact low _ ⟨w,w'⟩
    have eq (j) (w : j ∈ s) : j = m :=
      (mem_insert_iff.mp (h w)).resolve_right fun d => l ⟨j,w,d⟩
    obtain ⟨i,w⟩ := k
    exact ⟨i,w,fun j v => ((eq i w).trans (eq j v).symm).le⟩
  · intro i hi j hj k hk l d
    rcases mem_insert_iff.mp hj with h|h
    · subst j
      have mk : k = m := (mem_insert_iff.mp hk).resolve_right fun q => (below k q).not_ge d
      subst k
      rcases mem_insert_iff.mp hi with h|h
      · subst i
        have eq : sectionOf (insert m u.rows) m m = ∅ :=
          eq_empty_of_forall_notMem fun _ a => a.2.2.not_ge a.2.1
        rwa [eq]
      have eq : sectionOf (insert m u.rows) i m = {j ∈ u.rows | i ≤ j} :=
        Subset.antisymm (fun j a =>
          ⟨(mem_insert_iff.mp a.1).resolve_left fun e => a.2.2.ne e,a.2.1⟩)
          fun j a => ⟨.inr a.1,a.2,below j a.1⟩
      rw [eq]
      exact r ⟨i,h⟩
    have t := (mem_insert_iff.mp hi).resolve_left fun e => (below j h).not_ge (e ▸ l)
    rw [prev i j h]
    rcases mem_insert_iff.mp hk with eq|k'
    · subst k
      exact z ⟨i,t⟩ ⟨j,h⟩
    exact u.knows _ t _ h _ k' l d
  · intro j q d
    have eq := (mem_insert_iff.mp q).resolve_right d
    subst j
    exact below
  intro j q d
  have eq := (mem_insert_iff.mp q).resolve_right d
  subst j
  exact subset_union_left.trans t

theorem block [Uncountable X] (u : Stack ok K) (a : Often ok) (b : Suitable K)
    {m : Set X} (mc : m.Countable) (good : ok m) (empty : K ∅ m) :
    ∃ v ≥ u, ∃ M : ℕ → Set X, Chain ok K M ∧ M 0 = m ∧
      ∀ j, M (j+1) ∈ v.rows \ u.rows := by
  have step (x : Stack ok K) :
      ∃ n : Set X, ∃ y ≥ x, n ∈ y.rows \ x.rows ∧ m ⊆ n ∧
        ∀ s : Finset (Set X), (s : Family X) ⊆ insert m x.rows → K s n := by
    let Y := insert m x.rows
    let _ : Countable Y := (x.cnt.insert m).to_subtype
    have often := Often.count fun t : Finset Y => b (Subtype.val '' (t : Set Y))
      (t.finite_toSet.countable.image _)
    obtain ⟨n,⟨k,f⟩,y,l,e,g⟩ := x.after a b ((Often.include_set mc).and often)
    refine ⟨n,y,l,⟨e.symm ▸ mem_insert _ _,g⟩,k,?_⟩
    intro s d
    let t := (s : Family X)
    have c : (Subtype.val ⁻¹' t : Set Y).Finite := s.finite_toSet.preimage Subtype.val_injective.injOn
    have w : Subtype.val '' ((c.toFinset : Finset Y) : Set Y) = (s : Family X) := by
      rw [Finite.coe_toFinset]
      exact Subtype.image_preimage_coe Y t |>.trans (inter_eq_self_of_subset_right d)
    exact w ▸ f c.toFinset
  choose n y l e z t using step
  let x : ℕ → Stack ok K := Nat.rec u (fun _ => y)
  have mon : Monotone x := monotone_nat_of_le_succ fun j => l (x j)
  obtain ⟨v,w⟩ := limit x mon
  let M : ℕ → Set X
    | 0 => m
    | j+1 => n (x j)

  have inx (j k : ℕ) (lt : j ≤ k) : M (j+1) ∈ (x (k+1)).rows :=
    (show Before (x (j+1)) (x (k+1)) from mon (Nat.succ_le_succ lt)).sub (e (x j)).1
  have mem (j : ℕ) : M (j+1) ∈ v.rows \ u.rows := by
    refine ⟨(show Before _ _ from w (j+1)).sub (inx _ _ le_rfl),?_⟩
    exact fun r => (e (x j)).2 ((show Before _ _ from mon (Nat.zero_le j)).sub r)
  have all (j) : (M j).Countable ∧ ok (M j) := by
    cases j with
    | zero => exact ⟨mc,good⟩
    | succ j => exact v.good _ (mem j).1
  refine ⟨v,w 0,M,⟨fun j => (all j).2,fun j => (all j).1,?_,?_⟩,rfl,mem⟩
  · apply monotone_nat_of_le_succ
    rintro (_|j)
    · exact z _
    exact ((show Before _ _ from l (x (j+1))).earlier _ (e _).1 (e _).2 _ (inx j j le_rfl)).le
  rintro i j (_|k) g d
  · obtain rfl := Nat.eq_zero_of_le_zero d
    simpa using empty
  have fin := (finite_Ico i j).image M
  have eq : (fin.toFinset : Family X) = M '' Ico i j := fin.coe_toFinset
  rw [← eq]
  apply t (x k)
  rw [eq]
  rintro _ ⟨(_|r),h,rfl⟩
  · exact mem_insert _ _
  have lt : r+1 ≤ k := Nat.le_of_lt_succ (h.2.trans_le d)
  exact .inr ((show Before _ _ from mon lt).sub (inx r r le_rfl))

theorem difference (l : u ≤ v) (d : (v.rows \ u.rows).Nonempty) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Countable J)
      (_ : OrderBot J) (M : J → Set X), Chain ok K M ∧ range M = v.rows \ u.rows := by
  have h : Before u v := l
  let S := v.rows \ u.rows
  have sub : S ⊆ v.rows := sdiff_subset
  let _ : LinearOrder S := (v.chain.mono sub).linearOrder
  have min (a : Set S) (t : a.Nonempty) : ∃ i ∈ a, ∀ j ∈ a, i ≤ j := by
    obtain ⟨_,⟨i,e,rfl⟩,k⟩ := v.least (Subtype.val '' a)
      (by rintro _ ⟨i,_,rfl⟩; exact sub i.property) (t.image _)
    exact ⟨i,e,fun j m => k _ (mem_image_of_mem _ m)⟩
  have wf : WellFoundedLT S := WellFounded.wellFounded_iff_has_min.mpr fun a t => by
    obtain ⟨i,e,k⟩ := min a t
    exact ⟨i,e,fun j m => (k j m).not_gt⟩
  obtain ⟨i,_,bot⟩ := min univ ⟨⟨d.choose,d.choose_spec⟩,mem_univ _⟩
  let _ : OrderBot S := { bot := i, bot_le := fun j => bot j (mem_univ _) }
  refine ⟨↥S,inferInstance,wf,(v.cnt.mono sub).to_subtype,inferInstance,Subtype.val,
    ⟨fun j => (v.good _ j.property.1).2,fun j => (v.good _ j.property.1).1,
      fun _ _ a => a,?_⟩,Subtype.range_val⟩

  intro p q r a b
  have eq : (Subtype.val '' Ico p q) = sectionOf v.rows p.val q.val := by
    ext y
    constructor
    · rintro ⟨t,m,rfl⟩
      exact ⟨t.property.1,m.1,m.2⟩
    intro m
    have n : y ∉ u.rows := fun g => (h.earlier _ p.property.1 p.property.2 _ g).not_ge m.2.1
    exact ⟨⟨y,m.1,n⟩,⟨m.2.1,m.2.2⟩,rfl⟩
  rw [eq]
  exact v.knows _ p.property.1 _ q.property.1 _ r.property.1 a b

end Stack
end
end PaperII.Towers
