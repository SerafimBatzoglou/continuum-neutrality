import Moore.FiberStep

/-!
# Decided finite conditions and closed subiterations

A label is one graph entry of a finite partial coloring or Cohen map.
At stage i, a finite set of labels is allowed if the prefix grants
each pair, including the diagonal. A grant has a positive witness
supported below i. Only a set of witnesses for each pair is needed.
Restricting a condition to a dependency-closed set then retains its
proofs of validity. Enlarging the restriction lifts by a literal union.
-/

namespace Moore.FS

open Set
open Continuum (CCC Compatible)
open Moore.Fiber

abbrev Graph (I X : Type) := Set (I × X)

def On {I X : Type} (A : Set I) (p : Graph I X) : Prop :=
  ∀ z ∈ p, z.1 ∈ A

structure Plan (I X : Type) [LinearOrder I] where
  terms : I → X → X → Set (Graph I X)
  early : ∀ i x y, ∀ t ∈ terms i x y, On (Iio i) t

variable {I X K : Type} [LinearOrder I] {D : Plan I X} {A B C : Set I}

def Closed (D : Plan I X) (A : Set I) :=
  ∀ i ∈ A, ∀ x y, ∀ t ∈ D.terms i x y, On A t

theorem closed_empty (D : Plan I X) : Closed D ∅ := by
  intro _ h
  contradiction

theorem closed_univ (D : Plan I X) : Closed D univ := fun _ _ _ _ _ _ _ _ => mem_univ _

theorem closed_below (D : Plan I X) (i : I) : Closed D (Iio i) :=
  fun j hj x y t ht z hz => lt_trans (D.early j x y t ht z hz) hj

theorem Closed.inter (a : Closed D A) (b : Closed D B) : Closed D (A ∩ B) :=
  fun i hi x y t ht z hz => ⟨a i hi.1 x y t ht z hz,b i hi.2 x y t ht z hz⟩

theorem Closed.union (a : Closed D A) (b : Closed D B) : Closed D (A ∪ B) :=
  fun i hi x y t ht z hz => hi.imp (fun h => a i h x y t ht z hz)
    (fun h => b i h x y t ht z hz)

def cut (A : Set I) (p : Graph I X) : Graph I X := {z | z ∈ p ∧ z.1 ∈ A}

def Grants (D : Plan I X) (p : Graph I X) (i : I) (x y : X) :=
  ∃ t ∈ D.terms i x y, t ⊆ p

theorem Grants.mono {p q : Graph I X} {i : I} {x y : X}
    (h : Grants D p i x y) (sub : p ⊆ q) : Grants D q i x y := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t,ht,hs.trans sub⟩

def Valid (D : Plan I X) (p : Graph I X) : Prop :=
  ∀ i x y, (i,x) ∈ p → (i,y) ∈ p → Grants D p i x y

@[ext] structure Cond (D : Plan I X) (B : Set I) where
  graph : Graph I X
  fin : graph.Finite
  dom : On B graph
  valid : Valid D graph

instance : PartialOrder (Cond D B) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Set.Subset.trans k h
  le_antisymm _ _ h k := Cond.ext (Subset.antisymm k h)

def empty (D : Plan I X) (B : Set I) : Cond D B where
  graph := ∅
  fin := finite_empty
  dom := by simp [On]
  valid := by simp [Valid]

def incl (sub : A ⊆ B) (p : Cond D A) : Cond D B :=
  ⟨p.graph,p.fin,fun z h => sub (p.dom z h),p.valid⟩

def restrictTo (a : Closed D A) (p : Cond D B) : Cond D A where
  graph := cut A p.graph
  fin := p.fin.subset fun _ h => h.1
  dom := fun _ h => h.2
  valid := by
    intro i x y hx hy
    obtain ⟨t,ht,hs⟩ := p.valid i x y hx.1 hy.1
    exact ⟨t,ht,fun z hz => ⟨hs hz,a i hx.2 x y t ht z hz⟩⟩

theorem restrict_mono (a : Closed D A) : Monotone (restrictTo (B := B) a) :=
  fun _ _ h _ hz => ⟨h hz.1, hz.2⟩

theorem restrict_incl (a : Closed D A) (sub : A ⊆ B) (p : Cond D A) :
    restrictTo a (incl sub p) = p :=
  Cond.ext (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h,p.dom z h⟩⟩)

def splice (a : Closed D A) (sub : A ⊆ B) (p : Cond D B) (q : Cond D A)
    (le : q ≤ restrictTo a p) : Cond D B where
  graph := p.graph ∪ q.graph
  fin := p.fin.union q.fin
  dom := fun z h => h.elim (p.dom z) (fun h' => sub (q.dom z h'))
  valid := by
    intro i x y hx hy
    by_cases h : i ∈ A
    · have read (w : X) (hw : (i,w) ∈ p.graph ∪ q.graph) : (i,w) ∈ q.graph :=
        hw.elim (fun m => le ⟨m,h⟩) id
      exact (q.valid i x y (read x hx) (read y hy)).mono subset_union_right
    · have read (w : X) (hw : (i,w) ∈ p.graph ∪ q.graph) : (i,w) ∈ p.graph :=
        hw.resolve_right (fun m => h (q.dom _ m))
      exact (p.valid i x y (read x hx) (read y hy)).mono subset_union_left

theorem splice_exact {a : Closed D A} {sub : A ⊆ B} {p : Cond D B} {q : Cond D A}
    (le : q ≤ restrictTo a p) : restrictTo a (splice a sub p q le) = q := by
  apply Cond.ext
  ext z
  exact ⟨fun h => h.1.elim (fun m => le ⟨m,h.2⟩) id, fun h => ⟨Or.inr h,q.dom _ h⟩⟩

theorem project (a : Closed D A) (sub : A ⊆ B) : Project (restrictTo (B := B) a) where
  mono := restrict_mono a
  lift p q le := ⟨splice a sub p q le,subset_union_left,splice_exact le⟩

theorem restrict_ccc (a : Closed D A) (sub : A ⊆ B) (cc : CCC (Cond D B)) :
    CCC (Cond D A) := by
  intro S anti
  have inj : Function.Injective (incl (D := D) sub) :=
    Function.LeftInverse.injective (restrict_incl a sub)
  apply countable_of_injective_of_countable_image inj.injOn
  apply cc
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne ⟨r,u,v⟩
  apply anti hp hq (fun e => ne (congrArg _ e))
  exact ⟨restrictTo a r,by simpa only [restrict_incl] using restrict_mono a u,
    by simpa only [restrict_incl] using restrict_mono a v⟩

def Allow (D : Plan I X) (B : Set I) (i : I) (p : Cond D B) (x y : X) :=
  Grants D p.graph i x y ∧ Grants D p.graph i y x

theorem Allow.cut_below (a : Closed D A) (i : I) (earlier : B ∩ Iio i ⊆ A) :
    Allow D B i = Allow D A i ∘ restrictTo a := by
  have eq (p : Cond D B) (x y : X) :
      Grants D p.graph i x y ↔ Grants D (restrictTo a p).graph i x y := by
    constructor
    · rintro ⟨t,h,s⟩
      exact ⟨t,h,fun z hz => ⟨s hz,earlier ⟨p.dom z (s hz),D.early i x y t h z hz⟩⟩⟩
    · exact fun h => h.mono (fun _ hz => hz.1)
  funext p x y
  simp only [Allow, Function.comp_apply, ← eq]

/-- A cube over a common base, i.e. the ground presentation of the
finite power of the quotient combined with the base. -/
abbrev Cube (D : Plan I X) (A B : Set I) (K : Type) :=
  {p : K → Cond D B // ∀ k l, cut A (p k).graph = cut A (p l).graph}

def eval (k : K) (p : Cube D A B K) := p.val k

def trim (c : Closed D C) (ac : A ⊆ C) (p : Cube D A B K) : Cube D A C K where
  val k := restrictTo c (p.val k)
  property k l := by
    ext z
    have eq (j) : z ∈ cut A (restrictTo c (p.val j)).graph ↔ z ∈ cut A (p.val j).graph :=
      ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ac h.2⟩,h.2⟩⟩
    rw [eq,eq,p.property k l]

theorem eval_project (a : Closed D A) (sub : A ⊆ B) (k : K) :
    Project (eval (D := D) (A := A) (B := B) k) where
  mono _ _ h := h k
  lift p q le := by
    classical
    let Q := restrictTo a q
    have below (j : K) : Q ≤ restrictTo a (p.val j) := by
      change cut A (p.val j).graph ⊆ cut A q.graph
      rw [p.property j k]
      exact restrict_mono a le
    let r (j : K) := splice a sub (p.val j) Q (below j)
    let w (j : K) := if j = k then q else r j
    have eq (j : K) : cut A (w j).graph = Q.graph := by
      by_cases e : j = k
      · simp only [w,e,ite_eq_left rfl]; rfl
      · simp only [w,ite_eq_right e]
        exact congrArg Cond.graph (splice_exact (sub := sub) (below j))
    have ok (j) : w j ≤ p.val j := by
      by_cases e : j = k
      · subst j; simpa only [w,eval,ite_eq_left rfl] using le
      · simp only [w,ite_eq_right e]
        exact subset_union_left
    exact ⟨⟨w,fun j l => (eq j).trans (eq l).symm⟩,ok,show w k = q by simp [w]⟩

theorem ccc_of_pair {R : Type} [Preorder R]
    (h : ∀ {J : Type} [Uncountable J] (p : J → R), ∃ i j, i ≠ j ∧ Compatible (p i) (p j)) :
    CCC R := by
  intro T anti
  by_contra hu
  have := subtype_uncountable hu
  obtain ⟨i,j,ne,both⟩ := h (fun i : T => i.val)
  exact anti i.property j.property (fun e => ne (Subtype.ext e)) both

def Powers (D : Plan I X) (A B : Set I) :=
  ∀ (K : Type) [Finite K], CCC (Cube D A B K)

/-- Doubling over one fixed factor gives another finite cube. -/
theorem double_eval (cc : Powers D A B) [Finite K] (k : K) :
    CCC (Double (eval (D := D) (A := A) (B := B) k)) := by
  classical
  let J := Option (Bool × {j : K // j ≠ k})
  let atJ (b : Bool) (j : K) : J := if h : j = k then none else some (b,⟨j,h⟩)
  let E := eval (D := D) (A := A) (B := B) k
  let pack (z : Double E) : J → Cond D B
    | none => z.val.1.val k
    | some (false,j) => z.val.1.val j
    | some (true,j) => z.val.2.val j
  have eq (z : Double E) (j : J) : cut A (pack z j).graph = cut A (z.val.1.val k).graph := by
    cases j with
    | none => rfl
    | some w =>
      rcases w with ⟨b,j⟩
      cases b
      · exact z.val.1.property _ _
      · rw [show z.val.1.val k = z.val.2.val k from z.property]
        exact z.val.2.property _ _
  let enc (z : Double E) : Cube D A B J :=
    ⟨pack z,fun i j => (eq z i).trans (eq z j).symm⟩
  let read (r : Cube D A B J) (b : Bool) : Cube D A B K :=
    ⟨fun j => r.val (atJ b j),fun _ _ => r.property _ _⟩
  have left (z : Double E) (j : K) : pack z (atJ false j) = z.val.1.val j := by
    by_cases h : j = k
    · subst j; simp [atJ,pack]
    · simp [atJ,h,pack]
  have right (z : Double E) (j : K) : pack z (atJ true j) = z.val.2.val j := by
    by_cases h : j = k
    · subst j; simpa [atJ,pack] using (show z.val.1.val k = z.val.2.val k from z.property)
    · simp [atJ,h,pack]
  apply ccc_of_pair
  intro L inst p
  obtain ⟨i,j,ne,r,u,v⟩ := ccc_pair (cc J) (fun i => enc (p i))
  let w : Double E := ⟨(read r false,read r true),by
    change r.val (atJ false k) = r.val (atJ true k)
    simp [atJ]⟩
  have lift (z : Double E) (l : r ≤ enc z) : w ≤ z := by
    constructor
    · intro a
      change r.val (atJ false a) ≤ z.val.1.val a
      rw [← left z a]
      exact l _
    · intro a
      change r.val (atJ true a) ≤ z.val.2.val a
      rw [← right z a]
      exact l _
  exact ⟨i,j,ne,w,lift _ u,lift _ v⟩

end Moore.FS
