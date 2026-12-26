import Moore.PhiRules

/-!
# Reading the generic colors

The representation by finite graphs is used directly. To assign a fresh
color we simultaneously obtain all needed positive pair grants below the
prefix and splice this prefix extension into the condition. The total
color name assigns 0 when the node cannot be residual.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS Moore.Fiber
open Set Cardinal
open Continuum (Value CCC)

abbrev Full {I : Type} [LinearOrder I] (D : Plan I Label) := Cond D univ

variable {I : Type} [LinearOrder I] {D : Plan I Label} {i : I}

def proj (D : Plan I Label) (i : I) : Full D → Prior D i := restrictTo (closed_below D i)

theorem proj_ok (D : Plan I Label) (i : I) : Project (proj D i) :=
  project (closed_below D i) (subset_univ _)

theorem proj_onto (D : Plan I Label) (i : I) : Function.Surjective (proj D i) :=
  fun q => ⟨incl (subset_univ _) q,restrict_incl (closed_below D i) (subset_univ _) q⟩

theorem present {p : Full D} {x y : Label}
    (u : (i,x) ∈ p.graph) (v : (i,y) ∈ p.graph) :
    Allow D (Iio i) i (proj D i p) x y := by
  have m : Allow D univ i p x y := ⟨p.valid _ _ _ u v,p.valid _ _ _ v u⟩
  rw [Allow.cut_below (closed_below D i) i inter_subset_right] at m
  exact m

theorem insert_entry (p : Full D) (a : Label) (s : Prior D i)
    (ls : s ≤ proj D i p) (self : Allow D (Iio i) i s a a)
    (cross : ∀ y, (i,y) ∈ p.graph → Allow D (Iio i) i s a y) :
    ∃ q ≤ p, (i,a) ∈ q.graph ∧ q.graph ⊆ insert (i,a) (p.graph ∪ s.graph) := by
  let r := splice (closed_below D i) (subset_univ _) p s ls
  let G := insert (i,a) r.graph
  have sub : s.graph ⊆ G := fun _ h => Or.inr (Or.inr h)
  have old (y) (hy : (i,y) ∈ r.graph) : (i,y) ∈ p.graph :=
    hy.resolve_right fun h => lt_irrefl i (s.dom _ h)
  have val : Valid D G := by
    intro j x y hx hy
    by_cases ji : j = i
    · subst j
      have mem (z : Label) (hz : (i,z) ∈ G) : z = a ∨ (i,z) ∈ p.graph :=
        hz.imp (congrArg Prod.snd) (old _)
      rcases mem x hx with rfl|u <;> rcases mem y hy with rfl|v
      · exact self.1.mono sub
      · exact (cross _ v).1.mono sub
      · exact (cross _ u).2.mono sub
      · exact (p.valid _ _ _ u v).mono (fun _ h => Or.inr (Or.inl h))
    · have read (z : Label) (hz : (j,z) ∈ G) : (j,z) ∈ r.graph :=
        hz.resolve_left fun he => ji (congrArg Prod.fst he)
      exact (r.valid _ _ _ (read _ hx) (read _ hy)).mono (subset_insert _ _)
  exact ⟨⟨G,r.fin.insert _,fun _ _ => mem_univ _,val⟩,fun _ h => Or.inr (Or.inl h),
    mem_insert _ _,Subset.rfl⟩

variable {U : Input (Prior D i)} {h : TreeLaw U} {L : Listing (Prior D i)}

theorem together (g : (residual h L).GrantsFor (Allow D (Iio i) i))
    (p : Prior D i) (a : Label) (S : Set Label) (fs : S.Finite)
    (all : ∀ y ∈ S, (residual h L).Legal p a y) :
    ∃ q ≤ p, ∀ y ∈ S, Allow D (Iio i) i q a y := by
  induction S,fs using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨_,le_rfl,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨r,u,hx⟩ := g.dense (all x (mem_insert _ _))
    obtain ⟨q,v,rest⟩ := ih r
      (fun y hy => legal_down u (all y (mem_insert_of_mem _ hy)))
    exact ⟨q,v.trans u,fun y hy => hy.elim
      (fun e => e.symm ▸ g.down v hx) (rest y)⟩

theorem assign (g : (residual h L).GrantsFor (Allow D (Iio i) i))
    (p : Full D) (x : Node) (live : Survives U L (proj D i p) x) :
    ∃ q ≤ p, ∃ n, (i,x,n) ∈ q.graph := by
  classical
  by_cases hit : ∃ n, (i,x,n) ∈ p.graph
  · exact ⟨p,le_rfl,hit⟩
  obtain ⟨n,fresh⟩ := (p.fin.image (fun z => z.2.2)).exists_notMem
  let a : Label := (x,n)
  let S : Set Label := Prod.mk i ⁻¹' p.graph
  have fs : S.Finite := p.fin.preimage (fun _ _ _ _ e => congrArg Prod.snd e)
  have ok : ∀ y ∈ insert a S, (residual h L).Legal (proj D i p) a y := by
    intro y hy
    rcases hy with rfl|mem
    · refine ⟨live,live,?_⟩
      rintro q _ (⟨_,ne⟩|⟨ne,_⟩)
      · exact ne rfl
      · exact ne rfl
    have v : (i,y) ∈ p.graph := mem
    have active := (g.sound (present v v)).1
    refine ⟨live,active,?_⟩
    rintro q _ (⟨e,_⟩|⟨_,e,_⟩)
    · apply hit
      change x = y.1 at e
      exact ⟨y.2,by rw [e]; exact v⟩
    · exact fresh ⟨(i,y),v,e.symm⟩
  obtain ⟨s,ls,yes⟩ := together g (proj D i p) a _ (fs.insert a) ok
  obtain ⟨q,u,m,_⟩ := insert_entry p a s ls (yes a (mem_insert _ _))
    (fun y hy => yes y (Or.inr hy))
  exact ⟨q,u,n,m⟩

variable {P : Type} [Preorder P]

/-- Positive decision data for a total function separating distinct
comparable residual nodes. -/
structure Coloring (T : Input P) (W : Listing P) (A : P → Node → ℕ → Prop) : Prop where
  dense : ∀ p x, ∃ q ≤ p, ∃ n, A q x n
  down : ∀ {p q x n}, q ≤ p → A p x n → A q x n
  unique : ∀ {p x n m}, A p x n → A p x m → n = m
  separates : ∀ {p x y n}, Survives T W p x → Survives T W p y →
    Rel T p x y → A p x n → A p y n → x = y

def CertificateName (T : Input P) :=
  ∃ W A, Complete T W ∧ Coloring T W A

theorem certificate (g : (residual h L).GrantsFor (Allow D (Iio i) i))
    {T : Input (Full D)} (f : Factors T U (proj D i)) (list : Complete U L)
    (sq : CCC (Double (proj D i))) : CertificateName T := by
  let W : Listing (Full D) := fun j => L j ∘ proj D i
  let A (p : Full D) (x : Node) (n : ℕ) :=
    (i,x,n) ∈ p.graph ∨ (n = 0 ∧ ∀ q ≤ p, ¬Survives U L (proj D i q) x)
  have read {p : Full D} {x : Node} (s : Survives T W p x) : Survives U L (proj D i p) x := by
    refine ⟨f.live.mp s.1,?_⟩
    intro j m q l v
    obtain ⟨r,u,e⟩ := f.project.lift p q l
    exact s.2 j m r u (show L j (proj D i r) x by rw [e]; exact v)
  refine ⟨W,A,f.lift_complete h sq list,?_⟩
  constructor
  · intro p x
    by_cases ex : ∃ q ≤ p, Survives U L (proj D i q) x
    · obtain ⟨q,l,s⟩ := ex
      obtain ⟨r,u,n,m⟩ := assign g q x s
      exact ⟨r,u.trans l,n,Or.inl m⟩
    · exact ⟨_,le_rfl,0,Or.inr ⟨rfl,fun q u s => ex ⟨q,u,s⟩⟩⟩
  · intro p q x n l m
    exact m.imp (fun h => l h) (fun h => ⟨h.1,fun r u => h.2 r (u.trans l)⟩)
  · rintro p x n m (u|u) (v|v)
    · by_contra ne
      exact (g.sound (present u v)).2.2 _ le_rfl (Or.inl ⟨rfl,ne⟩)
    · exact (v.2 p le_rfl (g.sound (present u u)).1).elim
    · exact (u.2 p le_rfl (g.sound (present v v)).1).elim
    · exact u.1.trans v.1.symm
  · intro p x y n hx hy rel u v
    have mx := u.resolve_right fun k => k.2 _ le_rfl (read hx)
    have my := v.resolve_right fun k => k.2 _ le_rfl (read hy)
    by_contra ne
    exact (g.sound (present mx my)).2.2 _ le_rfl (Or.inr ⟨ne,rfl,Or.inl (f.rel.mp rel)⟩)

end Moore.PhiTree
