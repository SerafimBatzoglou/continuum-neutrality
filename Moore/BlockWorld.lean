import Moore.BlockSignals
import Moore.Builder

/-!
The finite block guard is insensitive to retyping the prefix presentation,
and gives an unconditional uniform first Cohen refinement. In a directed
world with the scheduled decisions, it supplies the block fields of View.
-/
namespace Moore.Mixed.Block.Table
open Set Branches Traces
open Iteration (Skeleton Signals Cond Books Presentation)
open Continuum (Index Cohen)
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q : Type} {A : Type u} {τ : Cardinal.{0}}
  (C : Table T Idx S)
  (H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V))
  {D E : O → Signals A (Alphabet J Idx V)} {i : O}

theorem accepts_adjust (h : ∀ j ≤ i, D j = E j)
    (R : Presentation (H.language D) i) (b : Books (Cond _ R) Idx) :
    C.accepts H (Order.succ i) (fun q : Cond _ R => q.plan) b =
      C.accepts H (Order.succ i) (fun q : Cond _ (H.adjust h R) => q.plan) (H.move h R b) := by
  funext d p
  have same : C.vote H (Order.succ i) (fun q : Cond _ R => q.plan) b p =
      C.vote H (Order.succ i) (fun q : Cond _ (H.adjust h R) => q.plan) (H.move h R b) p := by
    funext x e
    apply propext
    cases e
    · constructor
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
    · exact ⟨fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩,fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩⟩
  unfold accepts
  rw [same]

variable (D : O → Signals A (Alphabet J Idx V))
  [Preorder Q] {toPlan : Q → Iteration.Plan A (Alphabet J Idx V)} {b : Books Q Idx}

theorem refine_bits (aligned : C.Aligned H)
    (eq : (D i).accepts = C.accepts H i toPlan b)
    (d : Option (Alphabet J Idx V)) (r : Cohen V Bool) (hr : r ≤ (unpack d).bits) :
    ∃ e : Option (Alphabet J Idx V), (unpack e).bits = r ∧
      ∀ w, (H.language D).allowed i w d →
        (H.language D).allowed i w e ∧ H.value i e ≤ H.value i d := by
  let a := {(unpack d) with bits := r}
  refine ⟨pack a,by rw [unpack_pack],?_⟩
  intro w hw
  refine ⟨?_,?_⟩
  · by_cases e : w = ∅
    · exact Or.inl (Or.inr e)
    have hit : H.Positive i w ((D i).accepts d) := by
      rcases hw with (rfl|he)|m
      · obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr e
        exact ⟨p,⟨p,hp,H.refl _ _⟩,(D i).nil _⟩
      · contradiction
      · exact m
    obtain ⟨p,hp,m⟩ := hit
    rw [eq] at m
    refine Or.inr ⟨p,hp,?_⟩
    rw [eq]
    unfold accepts
    rw [unpack_pack]
    exact ⟨rfl,m.2.branch,m.2.unique,m.2.color,m.2.safe⟩
  · rw [aligned,aligned,unpack_pack]
    exact ⟨le_rfl,le_rfl,hr⟩

def firstCohen
    (K : Skeleton A (Alphabet J Idx (Index τ × ℕ)) (C.OrderSpace (Index τ × ℕ)))
    (U : O → Signals A (Alphabet J Idx (Index τ × ℕ)))
    {read : Q → Iteration.Plan A (Alphabet J Idx (Index τ × ℕ))} {book : Books Q Idx}
    (aligned : C.Aligned K)
    (eq : (U (Order.succ 0)).accepts = C.accepts K (Order.succ 0) read book) :
    Iteration.FirstCohen (K.language U) τ where
  bits d := (unpack d).bits
  mono w d e _ _ h := by
    change K.value (Order.succ 0) d ≤ K.value (Order.succ 0) e at h
    rw [aligned,aligned] at h
    exact h.2.2
  refine := C.refine_bits K U aligned eq

section Decisions
variable {R : Presentation (H.language D) i} {g : Set (Cond _ R)}

theorem vote_plan (book : Books (Cond _ R) Idx) (p : Cond _ R) (u : Idx × ℕ) (d : Bool) :
    C.vote H (Order.succ i) (fun q : Cond _ R => q.plan) book p.plan u d ↔
      if d then (book.book u.1 u.2).atCond p else (book.book u.1 u.2).no.atCond p := by
  constructor
  · rintro ⟨q,le,z⟩
    have h : p ≤ q := (H.through D i _ _).mpr le
    cases d
    · exact (book.book _ _).no.down h z
    · exact (book.book _ _).down h z
  · exact fun h => ⟨p,H.refl _ _,h⟩

theorem decisions (book : Books (Cond _ R) Idx)
    (dir : DirectedOn (· ≥ ·) g)
    (hit : ∀ k n, ∃ p ∈ g, (book.book k n).atCond p ∨ (book.book k n).no.atCond p)
    {s : Idx → Word}
    (word : ∀ k, Iteration.Log.WordMatches g (s k) (Iteration.decisions (book.book k))) :
    C.Agrees H (Order.succ i) (fun q : Cond _ R => q.plan) book
      ((fun q : Cond _ R => q.plan) '' g) s := by
  intro u d
  have at_image :
      (∃ p ∈ ((fun q : Cond _ R => q.plan) '' g),
        C.vote H (Order.succ i) (fun q : Cond _ R => q.plan) book p u d) ↔
        ∃ p ∈ g, if d then (book.book u.1 u.2).atCond p else (book.book u.1 u.2).no.atCond p := by
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,v⟩
      exact ⟨p,hp,(C.vote_plan H D book p u d).mp v⟩
    · rintro ⟨p,hp,v⟩
      exact ⟨p.plan,mem_image_of_mem _ hp,(C.vote_plan H D book p u d).mpr v⟩
  rw [at_image]
  cases d
  · constructor
    · intro e
      obtain ⟨p,hp,m|m⟩ := hit u.1 u.2
      · have bad := (word u.1 u.2).mpr ⟨p,hp,m⟩
        rw [e] at bad
        contradiction
      exact ⟨p,hp,m⟩
    · rintro ⟨p,hp,no⟩
      by_contra! e
      obtain ⟨q,hq,yes⟩ := (word u.1 u.2).mp (by simpa using e)
      obtain ⟨r,_,rp,rq⟩ := dir p hp q hq
      exact no r rp ((book.book _ _).down rq yes)
  · exact word u.1 u.2

theorem image_directed (live : g.Nonempty) (dir : DirectedOn (· ≥ ·) g) :
    H.Directed D i ((fun q : Cond _ R => q.plan) '' g) := by
  constructor
  · exact live.image _
  · rintro _ ⟨p,_,rfl⟩
    exact p.good
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r.plan,mem_image_of_mem _ hr,(H.through D i _ _).mp rp,
      (H.through D i _ _).mp rq⟩

end Decisions

section Bridge
open Ordinal Reading
variable {X Z M : Type} [PartialOrder X] [OrderBot X]
  {a β c : O} {hc : ω₁ < c} {K : Key}
  {G : Set (Iteration.Plan A (Alphabet J Idx V))} {s : Idx → Word}
  {P : Successor.Stage X Z M a β hc K}

/-- Only the node and ladder identifications of a stage remain to be supplied. -/
structure Site (i : O) (G : Set (Iteration.Plan A (Alphabet J Idx V)))
    (P : Successor.Stage X Z M a β hc K) where
  node : X → Set A
  injective : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → node x = node y → x = y
  available : ∀ x, x ≠ ⊥ → Iteration.Available (H.language D) i G (node x)
  allNodes : ∀ z, Iteration.Available (H.language D) i G z → ∃ x, x ≠ ⊥ ∧ node x = z
  below : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → (x < y ↔ H.Below (Order.succ i) (node x) (node y))
  height : ∀ x, x ≠ ⊥ → H.height (node x) = (P.ht x).toOrd.val
  item : Z ↪ A
  level : ∀ d, item d ∈ H.H (Order.succ i)
  allItems : ∀ d ∈ H.H (Order.succ i), ∃ t, item t = d
  contains : ∀ d x, x ≠ ⊥ → (item d ∈ node x ↔ d ∈ P.body x)
  label : M ↪ Alphabet J Idx V
  named : ∀ t, (D (Order.succ i)).named (label t)
  allLabels : ∀ l, (D (Order.succ i)).named l → ∃ t, label t = l
  reads : ∀ t x y, x ≠ ⊥ → x < y →
    ((H.language D).read (Order.succ i) G (label t) (node y) (node x) ↔
      Pass (P.label t) a β hc (P.node x) (P.node y) (P.target y))

def view (aligned : C.Aligned H)
    (eq : (D (Order.succ i)).accepts = C.accepts H (Order.succ i) toPlan b)
    (dir : H.Directed D i G) (ok : C.Agrees H (Order.succ i) toPlan b G s)
    (t : C.Site H D i G P) :
    Iteration.View (H.language D) i G P (Small (C.row (Order.succ i) s) V) where
  node := t.node
  injective := t.injective
  available := t.available
  allNodes := t.allNodes
  below := t.below
  height := t.height
  item := t.item
  level := t.level
  allItems := t.allItems
  contains := t.contains
  label := t.label
  named := t.named
  allLabels := t.allLabels
  reads := t.reads
  block y := pack y.raw
  allowed y := (C.accepted_iff H toPlan b D eq dir ok _).mpr ((allowed_pack _ _).mpr y.ok)
  allBlocks d hd := by
    have hy := (C.accepted_iff H toPlan b D eq dir ok _).mp hd
    exact ⟨⟨unpack d,hy.2⟩,hy.1⟩
  order y z := by
    change y ≤ z ↔ H.value (Order.succ i) (pack y.raw) ≤ H.value (Order.succ i) (pack z.raw)
    rw [aligned,aligned,unpack_pack,unpack_pack]
    rfl

end Bridge

end
end Moore.Mixed.Block.Table
