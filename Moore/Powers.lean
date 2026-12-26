import Moore.Subiteration
import Mathlib.Data.Set.Finite.Lattice

/-!
# All finite powers, including quotients over closed coordinate sets

We prove simultaneous ccc by induction on the last common coordinate
of a delta system. No induction hypothesis asserting preservation by
a product of forcings is used. Instead, the pullback square over one
component is a cube with 2n−1 components, handled by the same induction
hypothesis. The argument applies again with an arbitrary closed set A
in every component.
-/

namespace Moore.FS

open Set Cardinal
open Continuum (CCC Compatible)
open Moore.Fiber

variable {I X K J : Type} [LinearOrder I] {D : Plan I X} {A B C : Set I}

def earlier (A B : Set I) (i : I) := A ∪ B ∩ Iio i

theorem earlierClosed (a : Closed D A) (b : Closed D B) (i : I) :
    Closed D (earlier A B i) := a.union (b.inter (closed_below D i))

theorem earlierSub (ab : A ⊆ B) (i : I) : earlier A B i ⊆ B := union_subset ab inter_subset_left

def supp (p : Cube D A B K) : Set I :=
  ⋃ k ∈ (univ : Set K), Prod.fst '' (p.val k).graph

theorem mem_supp {p : Cube D A B K} {k : K} {i : I} {x : X} (h : (i,x) ∈ (p.val k).graph) :
    i ∈ supp p := mem_iUnion₂.mpr ⟨k,mem_univ _,(i,x),h,rfl⟩

theorem supp_subset (p : Cube D A B K) : supp p ⊆ B := by
  intro i h
  obtain ⟨k,_,z,hz,rfl⟩ := mem_iUnion₂.mp h
  exact (p.val k).dom z hz

theorem supp_finite [Finite K] (p : Cube D A B K) : (supp p).Finite :=
  finite_univ.biUnion fun k _ => (p.val k).fin.image _

def entries (p : Cube D A B K) (i : I) : Set (K × X) :=
  {z | (i,z.2) ∈ (p.val z.1).graph}

theorem entries_finite [Finite K] (p : Cube D A B K) (i : I) : (entries p i).Finite := by
  have fin : (⋃ k ∈ (univ : Set K), Prod.snd '' (p.val k).graph).Finite :=
    finite_univ.biUnion fun k _ => (p.val k).fin.image _
  apply (finite_univ.prod fin).subset
  intro z h
  exact ⟨mem_univ _,mem_iUnion₂.mpr ⟨z.1,mem_univ _,(i,z.2),h,rfl⟩⟩

theorem join_over (c : Closed D C) (ac : A ⊆ C) (cb : C ⊆ B)
    (p q : Cube D A B K) (s : Cube D A C K) (u : s ≤ trim c ac p) (v : s ≤ trim c ac q)
    (common : ∀ i ∈ supp p ∩ supp q, i ∉ C → ∀ k x y,
      (i,x) ∈ (p.val k).graph → (i,y) ∈ (q.val k).graph →
      Allow D C i (s.val k) x y) : Compatible p q := by
  let G (k : K) := ((p.val k).graph ∪ (q.val k).graph) ∪ (s.val k).graph
  have read (k : K) (z : I × X) (hz : z ∈ G k) (m : z.1 ∈ C) :
      z ∈ (s.val k).graph :=
    hz.elim (fun h => h.elim (fun l => u k ⟨l,m⟩) (fun l => v k ⟨l,m⟩)) id
  have good (k) : Valid D (G k) := by
    intro i x y hx hy
    by_cases h : i ∈ C
    · exact ((s.val k).valid _ _ _ (read _ _ hx h) (read _ _ hy h)).mono subset_union_right
    have out (z : X) : (i,z) ∉ (s.val k).graph := fun m => h ((s.val k).dom _ m)
    rcases hx.resolve_right (out x) with hx|hx <;> rcases hy.resolve_right (out y) with hy|hy
    · exact ((p.val k).valid _ _ _ hx hy).mono (fun _ hz => Or.inl (Or.inl hz))
    · exact (common i ⟨mem_supp hx,mem_supp hy⟩ h _ x y hx hy).1.mono subset_union_right
    · exact (common i ⟨mem_supp hy,mem_supp hx⟩ h _ y x hy hx).2.mono subset_union_right
    · exact ((q.val k).valid _ _ _ hx hy).mono (fun _ hz => Or.inl (Or.inr hz))
  let w (k : K) : Cond D B :=
    ⟨G k,((p.val k).fin.union (q.val k).fin).union (s.val k).fin,
      fun z h => h.elim (fun l => l.elim ((p.val k).dom z) ((q.val k).dom z))
        (fun l => cb ((s.val k).dom z l)),good k⟩
  have eq (k : K) : cut A (w k).graph = cut A (s.val k).graph :=
    Set.ext fun z => ⟨fun h => ⟨read k z h.1 (ac h.2),h.2⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
  exact ⟨⟨w,fun k l => (eq k).trans ((s.property k l).trans (eq l).symm)⟩,
    fun _ _ h => Or.inl (Or.inl h),fun _ _ h => Or.inl (Or.inr h)⟩

theorem base_cube (aa : CCC (Cond D A)) : Powers D A A := by
  intro K inst
  apply ccc_of_pair
  intro J un p
  rcases isEmpty_or_nonempty K with h|neK
  · have base : CCC Unit := fun _ _ => (Set.toFinite _).countable
    obtain ⟨i,j,ne,_⟩ := ccc_pair base (fun _ : J => ())
    exact ⟨i,j,ne,p i,le_rfl,fun k => isEmptyElim k⟩
  obtain ⟨k⟩ := neK
  have eq (i : J) (j : K) : (p i).val j = (p i).val k := by
    have sub (j : K) : ((p i).val j).graph = cut A ((p i).val j).graph :=
      Set.ext fun z => ⟨fun h => ⟨h,((p i).val j).dom _ h⟩,fun h => h.1⟩
    exact Cond.ext ((sub j).trans (((p i).property j k).trans (sub k).symm))
  obtain ⟨i,j,ne,r,u,v⟩ := ccc_pair aa (fun i => (p i).val k)
  exact ⟨i,j,ne,⟨fun _ => r,fun _ _ => rfl⟩,
    fun l => show r ≤ (p i).val l by rw [eq]; exact u,
    fun l => show r ≤ (p j).val l by rw [eq]; exact v⟩

def Stage (D : Plan I X) (A : Set I) (i : I) : Prop :=
  Nonempty (Fork (Allow D A i)) ∧ Singles (Allow D A i)

theorem stage_cube (a : Closed D A) (ac : A ⊆ C) [Finite K] [Uncountable J]
    (cc : Powers D A C) (i : I) (step : Stage D C i)
    (p : J → Cube D A B K) (c : Closed D C) (ear : B ∩ Iio i ⊆ C) :
    ∃ j l, j ≠ l ∧ ∃ s, s ≤ trim c ac (p j) ∧ s ≤ trim c ac (p l) ∧
      ∀ k x y, (i,x) ∈ ((p j).val k).graph → (i,y) ∈ ((p l).val k).graph →
        Allow D C i (s.val k) x y := by
  obtain ⟨⟨f⟩,single⟩ := step
  let Z (k : K) := Allow D C i ∘ eval (A := A) k
  have singles (k : K) : Singles (Z k) :=
    single.pull f (eval_project a ac k) (cc K) (double_eval cc k)
  let F (k : K) : Fork (Z k) := f.pull (eval_project a ac k)
  have ok (j : J) : Accept (Across Z) (trim c ac (p j)) (entries (p j) i) := by
    rintro ⟨k,x⟩ hx ⟨l,y⟩ hy e
    change k = l at e
    subst l
    have good : Allow D B i ((p j).val k) x y :=
      ⟨((p j).val k).valid _ _ _ hx hy, ((p j).val k).valid _ _ _ hy hx⟩
    rw [Allow.cut_below c i ear] at good
    exact good
  obtain ⟨j,l,ne,s,u,v,both⟩ := finite_entries (cc K) (acrossFork F) (acrossSingles singles)
    (fun j => trim c ac (p j)) (fun j => entries (p j) i) (fun j => entries_finite _ _) ok
  exact ⟨j,l,ne,s,u,v,fun k x y hx hy => both (k,x) hx (k,y) hy rfl⟩

theorem powers_step (a : Closed D A) (b : Closed D B) (aa : CCC (Cond D A))
    (stages : ∀ i ∈ B \ A, Stage D (earlier A B i) i)
    (ac : A ⊆ C) (cb : C ⊆ B) (before : ∀ i ∈ C \ A, earlier A B i ⊆ C)
    (ih : ∀ i ∈ C \ A, Powers D A (earlier A B i)) : Powers D A C := by
  intro K fin
  apply ccc_of_pair
  intro J un p
  obtain ⟨R,T,sys,big⟩ := Continuum.Delta.finite_system
    (fun j => supp (p j) \ A) (aleph0_lt_mk_iff.mpr un)
    (fun j => (supp_finite (p j)).sdiff)
  have : Uncountable T := aleph0_lt_mk_iff.mp big
  obtain ⟨w⟩ := (inferInstance : Nonempty T)
  have root := sys.1 w w.property
  have cross (j l : T) (ne : j ≠ l) (i) (m : i ∈ supp (p j) ∩ supp (p l)) (h : i ∉ A) :
      i ∈ R := sys.2 _ j.property _ l.property (fun e => ne (Subtype.ext e)) ⟨⟨m.1,h⟩,⟨m.2,h⟩⟩
  by_cases n : R.Nonempty
  · have rf : R.Finite := (supp_finite (p w)).subset (root.trans sdiff_subset)
    obtain ⟨i,hi,maxi⟩ := rf.exists_maximal n
    have ic : i ∈ C \ A := ⟨supp_subset _ (root hi).1,(root hi).2⟩
    have ib : i ∈ B \ A := ⟨cb ic.1,ic.2⟩
    let E := earlier A B i
    have ae : A ⊆ E := subset_union_left
    have e := earlierClosed a b i
    have ear : C ∩ Iio i ⊆ E := fun _ h => Or.inr ⟨cb h.1,h.2⟩
    obtain ⟨j,l,ne,s,u,v,both⟩ := stage_cube a ae (ih i ic) i (stages i ib)
      (fun j : T => p j) e ear
    refine ⟨j,l,fun h => ne (Subtype.ext h),
      join_over e ae (before i ic) _ _ s u v ?_⟩
    intro t m out
    have tr := cross j l ne t m (fun h => out (Or.inl h))
    have it : i ≤ t := le_of_not_gt (fun h => out (ear ⟨supp_subset _ m.1,h⟩))
    have eq := le_antisymm (maxi tr it) it
    subst t
    exact both
  · obtain ⟨j,l,ne,s,u,v⟩ := ccc_pair (base_cube aa K)
      (fun j : T => trim a Subset.rfl (p j))
    refine ⟨j,l,fun h => ne (Subtype.ext h),join_over a Subset.rfl ac _ _ s u v ?_⟩
    intro i m h
    exact (n ⟨i,cross j l ne i m h⟩).elim

theorem powers [WellFoundedLT I] (a : Closed D A) (b : Closed D B)
    (ab : A ⊆ B) (aa : CCC (Cond D A))
    (stages : ∀ i ∈ B \ A, Stage D (earlier A B i) i) : Powers D A B := by
  have every (i : I) : Powers D A (earlier A B i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply powers_step a b aa stages subset_union_left (earlierSub ab i)
      · intro j m
        have ji : j < i := (m.1.resolve_left m.2).2
        exact fun k hk => hk.imp_right (fun h => ⟨h.1,lt_trans h.2 ji⟩)
      · exact fun j m => ih j (m.1.resolve_left m.2).2
  exact powers_step a b aa stages ab Subset.rfl (fun i _ => earlierSub ab i) (fun i _ => every i)

/-- Recover the singleton hypothesis in a larger prefix from the ccc of
the full order. This is the step allowing the closed coordinates to move
to the front without any new chain-preservation assumption. -/
theorem singletons (cc : CCC (Cond D B)) {i : I}
    (ib : i ∈ B) (c : Closed D C) (cb : C ⊆ B) (ic : i ∉ C) (ear : B ∩ Iio i ⊆ C) :
    Singles (Allow D C i) := by
  intro L un p x ok
  let G (l : L) := insert (i,x l) (p l).graph
  have valid (l : L) : Valid D (G l) := by
    intro t y z hy hz
    by_cases h : t = i
    · subst t
      have same (w) (hw : (i,w) ∈ G l) : w = x l :=
        congrArg Prod.snd (hw.resolve_right fun m => ic ((p l).dom _ m))
      rw [same y hy,same z hz]
      exact (ok l).1.mono (subset_insert _ _)
    · have old (w) (hw : (t,w) ∈ G l) : (t,w) ∈ (p l).graph :=
        hw.resolve_left (fun he => h (congrArg Prod.fst he))
      exact ((p l).valid _ _ _ (old y hy) (old z hz)).mono (subset_insert _ _)
  let r (l : L) : Cond D B := ⟨G l,(p l).fin.insert _,by
    rintro z (rfl|h)
    · exact ib
    · exact cb ((p l).dom z h),valid l⟩
  obtain ⟨j,k,ne,s,u,v⟩ := ccc_pair cc r
  have both : Allow D B i s (x j) (x k) :=
    ⟨s.valid _ _ _ (u (mem_insert _ _)) (v (mem_insert _ _)),
      s.valid _ _ _ (v (mem_insert _ _)) (u (mem_insert _ _))⟩
  rw [Allow.cut_below c i ear] at both
  exact ⟨j,k,ne,restrictTo c s,fun z h => ⟨u (Or.inr h),(p j).dom _ h⟩,
    fun z h => ⟨v (Or.inr h),(p k).dom _ h⟩,both⟩

theorem empty_ccc (D : Plan I X) : CCC (Cond D ∅) := by
  intro S _
  apply Set.Subsingleton.countable
  intro p _ q _
  exact Cond.ext (Set.ext fun z => ⟨fun h => (p.dom z h).elim,fun h => (q.dom z h).elim⟩)

theorem Powers.ccc (h : Powers D A B) : CCC (Cond D B) := by
  apply ccc_of_pair
  intro L un p
  obtain ⟨j,k,ne,r,u,v⟩ := ccc_pair (h Unit)
    (fun i => (⟨fun _ => p i,fun _ _ => rfl⟩ : Cube D A B Unit))
  exact ⟨j,k,ne,r.val (),u (),v ()⟩

theorem Powers.square (h : Powers D A B) (a : Closed D A) :
    CCC (Double (restrictTo (B := B) a)) := by
  apply ccc_of_pair
  intro L un p
  let y (i : L) : Bool → Cond D B
    | false => (p i).val.1
    | true => (p i).val.2
  have eq (i : L) : cut A (y i false).graph = cut A (y i true).graph :=
    congrArg Cond.graph (p i).property
  let pack (i : L) : Cube D A B Bool := ⟨y i,by
    intro k l
    cases k <;> cases l
    · rfl
    · exact eq i
    · exact (eq i).symm
    · rfl⟩
  obtain ⟨j,k,ne,r,u,v⟩ := ccc_pair (h Bool) pack
  exact ⟨j,k,ne,⟨(r.val false,r.val true),Cond.ext (r.property _ _)⟩,
    ⟨u false,u true⟩,⟨v false,v true⟩⟩

/-- Ordinary finite powers of the finite-support iteration. -/
theorem finite_powers [WellFoundedLT I] (b : Closed D B)
    (stages : ∀ i ∈ B, Stage D (B ∩ Iio i) i) : Powers D ∅ B := by
  apply powers (closed_empty D) b (empty_subset _) (empty_ccc D)
  intro i hi
  simpa only [earlier,empty_union] using stages i hi.1

/-- Finite powers of every quotient, synchronized on the given base.
Only the original ordered stages have to satisfy the two-point test. -/
theorem quotient_powers [WellFoundedLT I] (a : Closed D A) (b : Closed D B)
    (ab : A ⊆ B) (stages : ∀ i ∈ B, Stage D (B ∩ Iio i) i) : Powers D A B := by
  have cc := (finite_powers b stages).ccc
  apply powers a b ab (restrict_ccc a ab cc)
  intro i hi
  have e := earlierClosed a b i
  have eb := earlierSub ab i
  have ie : i ∉ earlier A B i := fun m => hi.2 (m.resolve_right fun h => lt_irrefl i h.2)
  refine ⟨?_,singletons cc hi.1 e eb ie subset_union_right⟩
  have c := b.inter (closed_below D i)
  have sub : B ∩ Iio i ⊆ earlier A B i := subset_union_right
  obtain ⟨f⟩ := (stages i hi.1).1
  rw [Allow.cut_below c i (show earlier A B i ∩ Iio i ⊆ B ∩ Iio i from
    fun _ h => ⟨eb h.1,h.2⟩)]
  exact ⟨f.pull (project c sub)⟩

end Moore.FS
