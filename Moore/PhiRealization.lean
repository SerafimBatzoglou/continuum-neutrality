import Moore.PhiEvaluation
import Moore.NoCH

/-!
# The interface to ordinary tree presentations

A tree on a subset of ω₁ is coded by an active-domain bit for each pair
(height, node) and an order bit for each pair of such pairs. A name
can be local to a starting condition. We use a fixed family of dense
requests per name, chosen before the directed set is supplied.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS
open Set Cardinal
open Continuum (Value Index)

variable {P : Type} [Preorder P] {G : Set P} {C : Set Level}

def tag (S : Tree C) (x : C) : Node := (S.ht x,x.val)

theorem tag_inj (S : Tree C) : Function.Injective (tag S) :=
  fun _ _ h => Subtype.ext (congrArg Prod.snd h)

def describe (S : Tree C) : Field → Prop
  | .inl x => x ∈ range (tag S)
  | .inr (x,y) => ∃ a b, tag S a = x ∧ tag S b = y ∧ S.rel a b

def decode (G : Set P) (T : Input P) (l : Field) := Seen G (T l).atCond

theorem realizes_of_bits (S : Tree C) {T : Input P} (bits : decode G T = describe S) :
    Realizes G T S (tag S) := by
  refine ⟨tag_inj S,fun _ => rfl,?_,?_⟩
  · ext x
    exact Iff.of_eq (congrFun bits (.inl x))
  · intro x y
    change decode G T (.inr (tag S x,tag S y)) ↔ _
    rw [bits]
    constructor
    · rintro ⟨u,v,h,k,l⟩
      rwa [← tag_inj S h,← tag_inj S k]
    · exact fun h => ⟨x,y,rfl,rfl,h⟩

/-- Constant names test both the domain coding and the order coding. -/
def constant (P : Type) [Preorder P] (S : Tree C) : Input P :=
  fun l => Value.const P (describe S l)

theorem constant_bits (ne : G.Nonempty) (S : Tree C) :
    decode G (constant P S) = describe S := by
  obtain ⟨p,hp⟩ := ne
  funext l
  exact propext ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨p,hp,h⟩⟩

theorem constant_law (P : Type) [Preorder P] (S : Tree C) : TreeLaw (constant P S) := by
  constructor
  · rintro p _ ⟨x,rfl⟩
    exact ⟨x,x,rfl,rfl,S.refl _⟩
  · rintro p _ _ ⟨x,y,rfl,rfl,_⟩
    exact ⟨mem_range_self _,mem_range_self _⟩
  · rintro p _ _ ⟨x,y,rfl,rfl,h⟩
    exact S.mono h
  · rintro p _ _ _ ⟨x,y,rfl,rfl,h⟩ ⟨z,w,e,rfl,k⟩
    have yz := tag_inj S e
    subst z
    exact ⟨x,w,rfl,rfl,S.trans h k⟩
  · rintro p _ _ _ ⟨x,z,rfl,rfl,h⟩ ⟨y,w,rfl,e,k⟩ ht
    have wz := tag_inj S e
    subst w
    exact congrArg (tag S) (S.unique h k ht)
  · rintro p _ ⟨x,rfl⟩ i l
    obtain ⟨y,h,e⟩ := S.pred x i l
    exact ⟨p,le_rfl,tag S y,e,y,x,rfl,rfl,h⟩

structure LocalInput (P : Type) [Preorder P] where
  start : P
  input : Input P
  law : TreeBelow input start

def LocalInput.total (N : LocalInput P) := masked N.start N.input

theorem LocalInput.decode_total (N : LocalInput P) (d : DirectedSet G) (m : N.start ∈ G) :
    decode G N.total = decode G N.input := by
  funext l
  apply propext
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨q,hq,u,v⟩ := d p hp _ m
    exact ⟨q,hq,(masked_iff N.input l v).mp ((N.total l).down u k)⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨q,hq,u,v⟩ := d p hp _ m
    exact ⟨q,hq,(masked_iff N.input l v).mpr ((N.input l).down u k)⟩

/-- The coverage hypothesis is exclusively about tree bits. In a
forcing application the pool of names comes from the ground model. -/
def NameCoverage (G : Set P) (pool : Set (LocalInput P)) :=
  ∀ (C : Set Level) (S : Tree C), ∃ N ∈ pool,
    N.start ∈ G ∧ decode G N.input = describe S

/-- The part of a certificate name used in an outer interpretation.
All tests in these fields concern given conditions, indices, nodes and
numbers. None ranges over arbitrary new names. -/
structure Evidence (N : LocalInput P) where
  branches : Listing P
  assignments : P → Node → ℕ → Prop
  entries : Entries N.total branches
  colors : Coloring N.total branches assignments

namespace Evidence

variable {N : LocalInput P}

def tests (e : Evidence N) := requests N.total e.branches e.assignments

theorem dense (e : Evidence N) (c : Check) : DenseDown (e.tests c) :=
  requests_dense e.entries e.colors c

theorem realize (e : Evidence N) (d : DirectedSet G) (m : N.start ∈ G)
    (meet : ∀ c, Meets G (e.tests c)) (S : Tree C) (bits : decode G N.input = describe S) :
    Certificate S :=
  realized_certificate d e.entries e.colors meet
    (realizes_of_bits S ((N.decode_total d m).trans bits))

end Evidence

/-- This is the transfer theorem for a given pool of old names and their
stored decision data. Its hypotheses do not require the construction
itself or a preservation assertion for previously exhaustive lists. -/
theorem phi_from_evidence (d : DirectedSet G)
    (pool : Set (LocalInput P)) (names : NameCoverage G pool)
    (e : ∀ N ∈ pool, Evidence N)
    (meet : ∀ N, ∀ h : N ∈ pool, ∀ c, Meets G ((e N h).tests c)) : Moore.Phi := by
  intro C S
  obtain ⟨N,hN,m,bits⟩ := names C S
  exact (e N hN).realize d m (meet N hN) S bits

variable {τ : Cardinal.{0}} {D : Plan (Index τ) Label}

namespace Result

variable (r : Result τ D)

include r in
theorem names_for (N : LocalInput (Full D)) : CertificateName N.total :=
  r.phi _ N.law.mask

noncomputable def listFor (r : Result τ D) (N : LocalInput (Full D)) : Listing (Full D) :=
  (r.names_for N).choose

noncomputable def colorFor (r : Result τ D) (N : LocalInput (Full D)) :
    Full D → Node → ℕ → Prop := (r.names_for N).choose_spec.choose

noncomputable def demands (r : Result τ D) (N : LocalInput (Full D)) : Check → Set (Full D) :=
  requests N.total (r.listFor N) (r.colorFor N)

noncomputable def evidence (r : Result τ D) (N : LocalInput (Full D)) : Evidence N where
  branches := r.listFor N
  assignments := r.colorFor N
  entries := (r.names_for N).choose_spec.choose_spec.1.entries
  colors := (r.names_for N).choose_spec.choose_spec.2

theorem demands_dense (N : LocalInput (Full D)) (c : Check) : DenseDown (r.demands N c) :=
  requests_dense (r.names_for N).choose_spec.choose_spec.1.entries
    (r.names_for N).choose_spec.choose_spec.2 c

theorem certificate_on {G : Set (Full D)} (d : DirectedSet G)
    (N : LocalInput (Full D)) (m : N.start ∈ G) (meet : ∀ c, Meets G (r.demands N c))
    (S : Tree C) (bits : decode G N.input = describe S) : Certificate S := by
  have eq := (N.decode_total d m).trans bits
  obtain ⟨list,colors⟩ := (r.names_for N).choose_spec.choose_spec
  exact realized_certificate d list.entries colors meet (realizes_of_bits S eq)

/-- A single directed set meeting the specified families for a covering
pool of names suffices for the semantic first sentence. -/
theorem phi_of_coverage {G : Set (Full D)} (d : DirectedSet G)
    (pool : Set (LocalInput (Full D))) (names : NameCoverage G pool)
    (meet : ∀ N ∈ pool, ∀ c, Meets G (r.demands N c)) : Moore.Phi := by
  intro C S
  obtain ⟨N,hN,m,e⟩ := names C S
  exact r.certificate_on d N m (meet N hN) S e

/-- This check on the evaluation does not require a common generic set.
A directed set for each family of ℵ₁ dense sets is sufficient here. -/
theorem phi_of_meeting (r : Result τ D)
    (meet : ∀ R : Check → Set (Full D), (∀ c, DenseDown (R c)) →
      ∃ G : Set (Full D), DirectedSet G ∧ ∀ c, Meets G (R c)) : Moore.Phi := by
  intro C S
  obtain ⟨p,top⟩ := has_top D
  have h := constant_law (Full D) S
  let N : LocalInput (Full D) := ⟨p,constant _ S,
    ⟨fun _ => h.refl,fun _ => h.dom,fun _ => h.mono,fun _ => h.trans,
      fun _ => h.unique,fun _ => h.pred⟩⟩
  obtain ⟨G,d,hit⟩ := meet _ (r.demands_dense N)
  have l := (r.names_for N).choose_spec.choose_spec
  have ne : G.Nonempty := by
    obtain ⟨q,m,_⟩ := hit (.inr (.inl (digit 0)))
    exact ⟨q,m⟩
  have bits : decode G N.total = describe S := by
    rw [← constant_bits ne S]
    funext k
    apply propext
    constructor
    · rintro ⟨q,m,e⟩
      exact ⟨q,m,(masked_iff N.input k (top q)).mp e⟩
    · rintro ⟨q,m,e⟩
      exact ⟨q,m,(masked_iff N.input k (top q)).mpr e⟩
  exact realized_certificate d l.1.entries l.2 hit (realizes_of_bits S bits)

end Result

end Moore.PhiTree
