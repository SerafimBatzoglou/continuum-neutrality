import Moore.PhiInput

/-!
# Evaluating the positive decisions in a directed set

For each Boolean input there are at most ℵ₁ dense sets to meet. We prove
density and downward closure separately from the evaluation. A different
directed set can be used for each input.
-/

namespace Moore.PhiTree

open Moore.Branches
open Set Cardinal
open Continuum.Iteration.ListName (prod)

variable {P X : Type} [Preorder P] {G : Set P} {T : Input P} {L : Listing P}
  {A : P → Node → ℕ → Prop}

def DirectedSet (G : Set P) := ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q
def DenseDown (R : Set P) := (∀ p, ∃ q ≤ p, q ∈ R) ∧ ∀ p ∈ R, ∀ q ≤ p, q ∈ R
def Meets (G R : Set P) := ∃ p ∈ G, p ∈ R
def Seen (G : Set P) (F : P → Prop) := ∃ p ∈ G, F p
def Stable (F : P → Prop) := ∀ p q, q ≤ p → F p → F q

theorem joint (d : DirectedSet G) {F H : P → Prop} (u : Stable F) (v : Stable H)
    (a : Seen G F) (b : Seen G H) : Seen G (fun p => F p ∧ H p) := by
  obtain ⟨p,hp,mp⟩ := a
  obtain ⟨q,hq,mq⟩ := b
  obtain ⟨r,hr,l,k⟩ := d p hp q hq
  exact ⟨r,hr,u _ _ l mp,v _ _ k mq⟩

def settles (F : P → Prop) : Set P := {p | F p ∨ ∀ q ≤ p, ¬ F q}

theorem settles_dense {F : P → Prop} (u : Stable F) : DenseDown (settles F) := by
  constructor
  · intro p
    by_cases h : ∃ q ≤ p, F q
    · obtain ⟨q,l,m⟩ := h
      exact ⟨q,l,Or.inl m⟩
    · exact ⟨p,le_rfl,Or.inr fun q l m => h ⟨q,l,m⟩⟩
  · intro p m q l
    exact m.imp (u _ _ l) (fun n r k => n _ (k.trans l))

theorem sees_of_dense_below (d : DirectedSet G) {F : P → Prop}
    (meet : Meets G (settles F)) {p} (hp : p ∈ G)
    (dense : ∀ r ≤ p, ∃ s ≤ r, F s) : Seen G F := by
  obtain ⟨q,hq,m⟩ := meet
  rcases m with m|n
  · exact ⟨q,hq,m⟩
  obtain ⟨r,_,u,v⟩ := d p hp q hq
  obtain ⟨s,w,h⟩ := dense _ u
  exact (n s (w.trans v) h).elim

/-- Decisions for a listed path at a given height, membership in a removed
tail, the total color, and the predecessor of a given node. -/
abbrev Check := (Level × Level) ⊕ Node ⊕ Node ⊕ (Node × Level)

theorem check_size : #Check ≤ ℵ₁ := by
  have inf := aleph0_lt_aleph_one.{0}.le
  have pair {X Y : Type} (x : #X ≤ ℵ₁) (y : #Y ≤ ℵ₁) : #(X ⊕ Y) ≤ ℵ₁ := by
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add x y).trans_eq (add_eq_self inf)
  exact pair nodes_small (pair nodes_small (pair nodes_small (prod inf nodes_small level_card.le)))

def requests (T : Input P) (L : Listing P) (A : P → Node → ℕ → Prop) : Check → Set P
  | .inl (i,j) => settles (fun p => ∃ x : Node, x.1 = j ∧ L i p x)
  | .inr (.inl x) => settles (fun p => ∃ i < x.1, L i p x)
  | .inr (.inr (.inl x)) => {p | ∃ n, A p x n}
  | .inr (.inr (.inr (x,j))) => settles (fun p => ∃ y : Node, y.1 = j ∧ Rel T p y x)

def Ready (G : Set P) (T : Input P) (L : Listing P) (A : P → Node → ℕ → Prop) :=
  ∀ c, Meets G (requests T L A c)

/-- Entry validity quantifies only over conditions, nodes and levels.
The global exhaustion property from the construction is unnecessary
for evaluation. -/
structure Entries (T : Input P) (L : Listing P) : Prop where
  entry : ∀ i p x, L i p x → Path T p (L i)

theorem Complete.entries (h : Complete T L) : Entries T L := ⟨h.entry⟩

theorem Entries.down (list : Entries T L) {i p q x} (l : q ≤ p) (m : L i p x) :
    L i q x := (list.entry i p x m).down le_rfl l m

theorem requests_dense (list : Entries T L) (colors : Coloring T L A) (c : Check) :
    DenseDown (requests T L A c) := by
  rcases c with ⟨i,j⟩|x|x|⟨x,j⟩
  · apply settles_dense
    rintro p q l ⟨x,e,m⟩
    exact ⟨x,e,list.down l m⟩
  · apply settles_dense
    rintro p q l ⟨i,e,m⟩
    exact ⟨i,e,list.down l m⟩
  · refine ⟨fun p => colors.dense p x,?_⟩
    rintro p ⟨n,m⟩ q l
    exact ⟨n,colors.down l m⟩
  · apply settles_dense
    rintro p q l ⟨y,e,m⟩
    exact ⟨y,e,m.down l⟩

def domain (G : Set P) (T : Input P) := {x | Seen G (fun p => Live T p x)}
def order (G : Set P) (T : Input P) (x y : Node) := Seen G (fun p => Rel T p x y)

/-- Realization permits any injective height-preserving recoding of the
nodes. No requirements about the branches or the colors occur here. -/
structure Realizes (G : Set P) (T : Input P) (S : Tree X) (code : X → Node) : Prop where
  inj : Function.Injective code
  height : ∀ x, (code x).1 = S.ht x
  nodes : domain G T = range code
  rel : ∀ x y, order G T (code x) (code y) ↔ S.rel x y

/-- A presentation can also be recovered directly from the input bits. -/
def evaluated (d : DirectedSet G) (h : TreeLaw T) (ok : Ready G T L A) :
    Tree (domain G T) where
  ht x := x.val.1
  rel x y := order G T x.val y.val
  refl x := by
    obtain ⟨p,hp,m⟩ := x.property
    exact ⟨p,hp,h.refl m⟩
  trans := by
    rintro x y z ⟨p,hp,m⟩ ⟨q,hq,n⟩
    obtain ⟨r,hr,u,v⟩ := d _ hp _ hq
    exact ⟨r,hr,h.trans (m.down u) (n.down v)⟩
  mono := by
    rintro x y ⟨_,_,m⟩
    exact h.mono m
  pred x j hj := by
    obtain ⟨p,hp,m⟩ := x.property
    have demand : Meets G (settles (fun q => ∃ y : Node, y.1 = j ∧ Rel T q y x.val)) :=
      ok (.inr (.inr (.inr (x.val,j))))
    obtain ⟨q,hq,y,e,hy⟩ := sees_of_dense_below d demand hp
      (fun r u => h.pred (m.down u) j hj)
    exact ⟨⟨y,q,hq,(h.dom hy).1⟩,⟨q,hq,hy⟩,e⟩
  unique := by
    rintro x y z ⟨p,hp,m⟩ ⟨q,hq,n⟩ e
    obtain ⟨r,_,u,v⟩ := d _ hp _ hq
    exact Subtype.ext (h.unique (m.down u) (n.down v) e)

theorem evaluated_realizes (d : DirectedSet G) (h : TreeLaw T) (ok : Ready G T L A) :
    Realizes G T (evaluated d h ok) Subtype.val where
  inj := Subtype.val_injective
  height _ := rfl
  nodes := (Subtype.range_val).symm
  rel _ _ := Iff.rfl

variable {S : Tree X} {code : X → Node}

def Recorded (G : Set P) (L : Listing P) (i : Level) (x : Node) :=
  Seen G (fun p => L i p x)

theorem recorded_le (d : DirectedSet G) (list : Entries T L)
    {i : Level} {x y : Node} (a : Recorded G L i x) (b : Recorded G L i y)
    (le : x.1 ≤ y.1) : order G T x y := by
  obtain ⟨p,hp,m⟩ := a
  obtain ⟨q,hq,n⟩ := b
  obtain ⟨r,hr,u,v⟩ := d _ hp _ hq
  exact ⟨r,hr,(list.entry i p x m).chain u (list.down u m) (list.down v n) le⟩

theorem read_entry (d : DirectedSet G) (list : Entries T L)
    (ok : Ready G T L A) (rep : Realizes G T S code) (i : Level) :
    ∃ e : Option (Branch S), ∀ x, Recorded G L i (code x) ↔
      ∃ B, e = some B ∧ B.node (S.ht x) = x := by
  classical
  by_cases active : ∃ p ∈ G, ∃ z, L i p z
  · obtain ⟨p,hp,z,m⟩ := active
    have every (j : Level) : ∃ x, S.ht x = j ∧ Recorded G L i (code x) := by
      have demand : Meets G (settles (fun q => ∃ y : Node, y.1 = j ∧ L i q y)) :=
        ok (.inl (i,j))
      obtain ⟨q,hq,y,e,n⟩ := sees_of_dense_below d demand hp
        (fun r u => (list.entry i p z m).dense r u j)
      have dom : y ∈ domain G T := ⟨q,hq,(list.entry i q y n).live le_rfl n⟩
      rw [rep.nodes] at dom
      obtain ⟨x,rfl⟩ := dom
      exact ⟨x,(rep.height x).symm.trans e,q,hq,n⟩
    choose b hb hit using every
    have ch : ∀ ⦃k j⦄, k ≤ j → S.rel (b k) (b j) := by
      intro k j l
      apply (rep.rel _ _).mp
      exact recorded_le d list (hit k) (hit j) (by rw [rep.height,rep.height,hb,hb]; exact l)
    let B : Branch S := ⟨b,hb,fun h => ch h⟩
    refine ⟨some B,?_⟩
    intro x
    constructor
    · intro h
      refine ⟨B,rfl,?_⟩
      have rel := recorded_le d list (hit (S.ht x)) h
        (by rw [rep.height,rep.height,hb])
      exact S.unique ((rep.rel _ _).mp rel) (S.refl _) (hb _)
    · rintro ⟨C,e,l⟩
      cases e
      have hx : Recorded G L i (code (B.node (S.ht x))) := hit _
      rw [l] at hx
      exact hx
  · refine ⟨none,?_⟩
    intro x
    constructor
    · rintro ⟨p,hp,m⟩
      exact (active ⟨p,hp,_,m⟩).elim
    · rintro ⟨_,e,_⟩
      contradiction

theorem realized_certificate (d : DirectedSet G) (list : Entries T L) (colors : Coloring T L A)
    (ok : Ready G T L A) (rep : Realizes G T S code) : Certificate S := by
  classical
  choose W hW using read_entry d list ok rep
  have live (x : X) (res : x ∈ Residual W) : Seen G (fun p => Survives T L p (code x)) := by
    have dom : code x ∈ domain G T := rep.nodes.symm ▸ mem_range_self _
    obtain ⟨p,hp,u⟩ := dom
    have req : Meets G (settles (fun q => ∃ i < (code x).1, L i q (code x))) :=
      ok (.inr (.inl (code x)))
    obtain ⟨q,hq,hq'⟩ := req
    rcases hq' with ⟨i,hi,m⟩|out
    · obtain ⟨B,e,k⟩ := (hW i x).mp ⟨q,hq,m⟩
      exact (res i (hi.trans_eq (rep.height _)) B e k).elim
    · obtain ⟨r,hr,v,w⟩ := d _ hp _ hq
      exact ⟨r,hr,u.down v,fun i hi s l m => out s (l.trans w) ⟨i,hi,m⟩⟩
  have col (x : X) : ∃ n, Seen G (fun p => A p (code x) n) := by
    obtain ⟨p,hp,n,m⟩ := ok (.inr (.inr (.inl (code x))))
    exact ⟨n,p,hp,m⟩
  choose f hf using col
  refine ⟨W,f,?_⟩
  intro x y hx hy rel eq
  obtain ⟨p,hp,u⟩ := live x hx
  obtain ⟨q,hq,v⟩ := live y hy
  obtain ⟨r,hr,w⟩ := (rep.rel _ _).mpr rel
  obtain ⟨s,hs,t⟩ := hf x
  obtain ⟨k,hk,m⟩ := hf y
  obtain ⟨a,ha,ap,aq⟩ := d _ hp _ hq
  obtain ⟨b,hb,bs,bk⟩ := d _ hs _ hk
  obtain ⟨c,hc,ca,cb⟩ := d _ ha _ hb
  obtain ⟨z,_,zc,zr⟩ := d _ hc _ hr
  rw [eq] at t
  exact rep.inj (colors.separates (u.down (zc.trans (ca.trans ap))) (v.down (zc.trans (ca.trans aq)))
    (w.down zr) (colors.down (zc.trans (cb.trans bs)) t) (colors.down (zc.trans (cb.trans bk)) m))

end Moore.PhiTree
