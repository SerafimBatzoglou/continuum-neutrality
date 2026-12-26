import Moore.FutureBoolean

/-!
A chain condition for live entries below arbitrary prefix conditions.
The labels need not be distinct. A family is large when its possible
labels remain uncountable below every strengthening of a base.
-/
namespace Moore.Relative
open Continuum (Compatible Value)
open Set
noncomputable section

variable {Q P I L J K : Type} [Preorder Q] [Preorder P]

def Cover (Q : Type) [Preorder Q] :=
  ∀ (J : Type) [Countable J] (D : J → Set Q) (b : Q),
    (∀ j, ∀ q ≤ b, ∃ r ≤ q, r ∈ D j) →
    ∃ q ≤ b, ∀ j, ∃ s : Set Q, s.Countable ∧ s ⊆ D j ∧
      ∀ r ≤ q, ∃ t ∈ s, Compatible r t

def live (q : I → Q) (l : I → L) (b : Q) := {x | ∃ i, Compatible b (q i) ∧ l i = x}

def Big (q : I → Q) (l : I → L) (b : Q) : Prop :=
  ∀ r ≤ b, ¬(live q l r).Countable

def RCC (Q P : Type) [Preorder Q] [Preorder P] : Prop :=
  ∀ {I L : Type} (q : I → Q) (l : I → L) (p : I → P) {b}, Big q l b →
    ∃ i j, l i ≠ l j ∧ Compatible (q i) (q j) ∧ Compatible (p i) (p j)

theorem symm {x y : Q} (h : Compatible x y) : Compatible y x := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,b,a⟩

theorem weaken {x y s t : Q} (h : Compatible x y) (a : x ≤ s) (b : y ≤ t) :
    Compatible s t := by
  obtain ⟨z,u,v⟩ := h
  exact ⟨z,u.trans a,v.trans b⟩

variable {q : I → Q} {l : I → L} {b : Q}

theorem Cover.collect (h : Cover Q) [Countable J] (A : J → Set I)
    (each : ∀ j, ∀ r ≤ b, ∃ s ≤ r, (live (fun i : A j => q i) (fun i => l i) s).Countable) :
    ∃ s ≤ b, (l '' {i | Compatible s (q i) ∧ ∃ j, i ∈ A j}).Countable := by
  let D (j) := {s | (live (fun i : A j => q i) (fun i => l i) s).Countable}
  obtain ⟨s,sb,H⟩ := h J D b each
  choose B cnt sub hit using H
  refine ⟨s,sb,(countable_iUnion (fun j => (cnt j).biUnion
    (fun r hr => show (live (fun i : A j => q i) (fun i => l i) r).Countable
      from sub j hr))).mono ?_⟩
  rintro _ ⟨i,⟨⟨t,ts,ti⟩,j,ij⟩,rfl⟩
  obtain ⟨r,hr,u,ut,ur⟩ := hit j t ts
  exact mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨r,hr,⟨i,ij⟩,⟨u,ur,ut.trans ti⟩,rfl⟩⟩

theorem Cover.thin (h : Cover Q) [Countable J] (f : I → J) (big : Big q l b) :
    ∃ j, ∃ s ≤ b, Big (fun i : {i | f i = j} => q i) (fun i => l i) s := by
  by_contra! bad
  obtain ⟨s,sb,cnt⟩ := h.collect (q := q) (l := l) (b := b) (fun j => {i | f i = j}) (by
    intro j r rb
    have no := bad j r rb
    unfold Big at no
    push Not at no
    exact no)
  apply big s sb
  apply cnt.mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,⟨hi,f i,rfl⟩,rfl⟩

theorem Big.one (big : Big q l b) : ∃ i, Compatible b (q i) := by
  by_contra! no
  apply big b le_rfl
  exact countable_empty.mono (fun x ⟨i,h,_⟩ => (no i h).elim)

/-- If each value occurs with incompatible conditions whenever the
original labels differ, largeness passes to these values. -/
theorem Cover.relabel (h : Cover Q) (big : Big q l b) (f : I → K)
    (inj : ∀ i j, Compatible (q i) (q j) → f i = f j → l i = l j) : Big q f b := by
  intro r rb cnt
  let _ := cnt.to_subtype
  obtain ⟨s,sr,small⟩ := h.collect (q := q) (l := l) (b := r)
    (fun x : live q f r => {i | f i = x.val}) (by
      intro x a _
      by_cases yes : ∃ i, f i = x.val ∧ Compatible a (q i)
      · obtain ⟨i,ix,t,ta,ti⟩ := yes
        refine ⟨t,ta,(countable_singleton (l i)).mono ?_⟩
        rintro _ ⟨j,⟨u,ut,uj⟩,rfl⟩
        exact inj j i ⟨u,uj,ut.trans ti⟩ (j.property.trans ix.symm)
      refine ⟨a,le_rfl,countable_empty.mono ?_⟩
      rintro _ ⟨i,c,_⟩
      exact (yes ⟨i,i.property,c⟩).elim)
  apply big s (sr.trans rb)
  apply small.mono
  rintro _ ⟨i,c,rfl⟩
  exact ⟨i,⟨c,⟨f i,i,weaken c sr le_rfl,rfl⟩,rfl⟩,rfl⟩

abbrev Below (q : I → Q) := {x : Q × I // x.1 ≤ q x.2}

theorem select (q : I → Q) (R : I → I → Prop) (sym : ∀ {i j}, R i j → R j i)
    (refl : ∀ i, R i i) :
    ∃ T : Set (Below q),
      (∀ i ∈ T, ∀ j ∈ T, Compatible i.val.1 j.val.1 → R i.val.2 j.val.2 → i = j) ∧
      ∀ i, ∀ s ≤ q i, ∃ x ∈ T, Compatible s x.val.1 ∧ R i x.val.2 := by
  let A := {S : Set (Below q) | ∀ i ∈ S, ∀ j ∈ S,
    Compatible i.val.1 j.val.1 → R i.val.2 j.val.2 → i = j}
  have up : ∀ c ⊆ A, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ S ∈ A, ∀ T ∈ c, T ⊆ S := by
    intro c sub chain _
    refine ⟨⋃₀ c,?_,fun _ m => subset_sUnion_of_mem m⟩
    intro i hi j hj
    obtain ⟨s,hs,si⟩ := mem_sUnion.mp hi
    obtain ⟨t,ht,tj⟩ := mem_sUnion.mp hj
    obtain ⟨u,hu,su,tu⟩ := chain.directedOn _ hs _ ht
    exact sub hu i (su si) j (tu tj)
  obtain ⟨T,_,ok,mx⟩ := zorn_subset_nonempty A up ∅ (by intro i h; exact h.elim)
  refine ⟨T,ok,?_⟩
  intro i s si
  let x : Below q := ⟨(s,i),si⟩
  by_contra no
  have ins : insert x T ∈ A := by
    rintro a (rfl|ma) b (rfl|mb) c e
    · rfl
    · exact (no ⟨b,mb,c,e⟩).elim
    · exact (no ⟨a,ma,symm c,sym e⟩).elim
    · exact ok a ma b mb c e
  exact no ⟨x,mx ins (subset_insert _ _) (mem_insert _ _),⟨s,le_rfl,le_rfl⟩,refl i⟩

theorem force_rcc (h : Cover Q) (cc : Iteration.Future.ForceBound Q P) : RCC Q P := by
  intro I L q l p b big
  by_contra bad
  obtain ⟨T,ok,hit⟩ := select q (fun i j => l i = l j) Eq.symm (fun _ => rfl)
  let f := fun i : T => i.val.val.1
  let g := fun i : T => i.val.val.2
  have le (i : T) : f i ≤ q (g i) := i.val.property
  have large : Big f (l ∘ g) b := by
    intro s sb cnt
    apply big s sb (cnt.mono ?_)
    rintro _ ⟨i,⟨u,us,ui⟩,rfl⟩
    obtain ⟨x,m,c,e⟩ := hit i u ui
    exact ⟨⟨x,m⟩,weaken c us le_rfl,e.symm⟩
  have law (i j : T) (a : Compatible (f i) (f j))
      (d : Compatible (p (g i)) (p (g j))) : i = j := by
    apply Subtype.ext
    exact ok _ i.property _ j.property a
      (by_contra fun e => bad ⟨g i,g j,e,weaken a (le i) (le j),d⟩)
  have many := h.relabel large (p ∘ g)
    (fun i j c e => congrArg (l ∘ g) (law _ _ c ⟨_,le_rfl,e.le⟩))
  let a := fun x => Iteration.readSet (f '' {i | p (g i) = x})
  have yes : (Iteration.Future.anti a).atCond b := by
    apply (Iteration.Future.anti_at ..).mpr
    intro r _ x y hx hy comp
    obtain ⟨u,ur,_,⟨i,ix,rfl⟩,ui⟩ := hx _ le_rfl
    obtain ⟨v,vu,_,⟨j,jy,rfl⟩,vj⟩ := hy _ ur
    have ex : p (g i) = x := ix
    have ey : p (g j) = y := jy
    subst x y
    exact congrArg (p ∘ g) (law _ _ ⟨v,vu.trans ui,vj⟩ comp)
  obtain ⟨s,sb,small⟩ := (Iteration.Future.small_at ..).mp (cc _ _ yes) b le_rfl
  apply many s sb (small.mono ?_)
  rintro _ ⟨i,⟨u,us,ui⟩,rfl⟩
  exact ⟨u,us,fun v vu => ⟨v,le_rfl,f i,⟨i,rfl,rfl⟩,vu.trans ui⟩⟩

end
end Moore.Relative
