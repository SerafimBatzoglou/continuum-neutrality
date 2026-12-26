import Moore.World
import Moore.Log

/-!
Recursion on the actual level, including dummy limit levels. No
catalogue for the final forcing is required by the recursion. Levels
which have not been constructed can be filled with any default.
-/
namespace Moore.Iteration.Skeleton
open Moore.Traces Set Cardinal Ordinal
open Continuum (Index Value)
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
variable (S : Skeleton A L B) {D E : O → Signals A L} {i : O}

def empty : Signals A L :=
  ⟨fun _ => False,fun _ _ _ _ => False,fun d _ => d = none,fun _ => rfl⟩

def build (next : O → (O → Signals A L) → Signals A L) : O → Signals A L :=
  WellFounded.fix wellFounded_lt fun k f => next k (fun j => if h : j < k then f j h else empty)

theorem build_spec (next : O → (O → Signals A L) → Signals A L) (k : O) :
    ∃ E, (∀ j < k, E j = build next j) ∧ build next k = next k E := by
  refine ⟨fun j => if j < k then build next j else empty,fun j h => by simp [h],?_⟩
  conv => lhs; unfold build; rw [WellFounded.fix_eq]
  rfl

theorem same_good (h : ∀ j ≤ i, D j = E j) (p : Plan A L) :
    Good (S.language D) i p ↔ Good (S.language E) i p := by
  have changeD {D E : O → Signals A L} (e : ∀ j ≤ i, D j = E j)
      (g : Good (S.language D) i p) : Good (S.language E) i p := by
    refine ⟨g.gen,g.data,g.chain,?_,?_⟩
    · intro k
      rcases le_or_gt k i with hk|hk
      · have t := g.typed k
        simp only [Typed,language,e k hk] at t ⊢
        exact t
      · rw [(above_empty _ g hk).2]
        exact typed_blank _ _
    · intro k hk w hw
      have t := g.valid k hk w hw
      simp only [Checks,evalAt,language,e k hk] at t ⊢
      exact t
  exact ⟨changeD h,changeD (fun k hk => (h k hk).symm)⟩

def adjust (h : ∀ j ≤ i, D j = E j) (R : Presentation (S.language D) i) :
    Presentation (S.language E) i where
  persistent := S.persistent E
  carrier := R.carrier
  read := R.read
  good x := (S.same_good h _).mp (R.good x)
  onto p hp := R.onto p ((S.same_good h _).mpr hp)

variable (h : ∀ j ≤ i, D j = E j) (R : Presentation (S.language D) i)

def forth : Continuum.Projection (Cond _ (S.adjust h R)) (Cond _ R) where
  proj p := ⟨p.val⟩
  mono := fun _ _ t => t
  lift := fun _ q e => ⟨⟨q.val⟩,e,le_rfl⟩

def back : Continuum.Projection (Cond _ R) (Cond _ (S.adjust h R)) where
  proj p := ⟨p.val⟩
  mono := fun _ _ t => t
  lift := fun _ q e => ⟨⟨q.val⟩,e,le_rfl⟩

open Continuum.BooleanTest (pull pull_join)

theorem ladder_pull {P Q : Type} [Preorder P] [Preorder Q]
    (π : Continuum.Projection P Q) {C : Table Q} (hc : Ladder C) :
    Ladder (fun a => pull π (C a)) := by
  intro δ lim p
  obtain ⟨a,b,c,d,e⟩ := hc δ lim (π.proj p)
  refine ⟨?_,b,c,d,?_⟩
  · intro n
    have t : (pull π (⨆ j, C (δ,n,j))).atCond p := a n
    rwa [pull_join] at t
  · intro x hx
    have t : (pull π (⨆ n, ⨆ j : Ici x, C (δ,n,j.val))).atCond p := e x hx
    simpa only [pull_join] using t

variable {K : Type} (b : Books (Cond _ R) K)

def move : Books (Cond _ (S.adjust h R)) K where
  book k n := pull (S.forth h R) (b.book k n)
  catalog k t := pull (S.forth h R) (b.catalog k t)
  onto := by
    intro x
    obtain ⟨k,hk⟩ := b.onto (fun n => pull (S.back h R) (x n))
    exact ⟨k,funext fun n => Value.ext fun p => by simp only [hk]; rfl⟩
  full := by
    intro x
    obtain ⟨k,hk⟩ := b.full (fun n => pull (S.back h R) (x n))
    exact ⟨k,funext fun n => Value.ext fun p => by simp only [hk]; rfl⟩

theorem move_ladder (l : K) :
    Ladder ((S.move h R b).catalog l) ↔ Ladder (b.catalog l) := by
  refine ⟨fun ok => ?_,ladder_pull (S.forth h R)⟩
  have eq : (fun d => pull (S.back h R) ((S.move h R b).catalog l d)) = b.catalog l :=
    funext fun _ => Value.ext fun _ => Iff.rfl
  exact eq ▸ ladder_pull (S.back h R) ok

variable {θ τ : Cardinal.{0}}

theorem cc_of_same (eq : ∀ j ≤ i, D j = E j) (cc : CC (S.language E) i θ) :
    CC (S.language D) i θ := by
  intro I big p hp
  obtain ⟨a,c,ne,q,hq,u,v⟩ := cc I big p (fun a => (S.same_good eq _).mp (hp a))
  exact ⟨a,c,ne,q,(S.same_good eq _).mpr hq,u,v⟩

/-- A stage rule can depend on the actual catalogue but must be
unchanged by the canonical retyping of the prefix presentation. -/
structure Handler (τ : Cardinal.{0}) where
  apply : ∀ (i : O) (D : O → Signals A L) (R : Presentation (S.language D) i),
    Books (Cond _ R) (Index τ) → Signals A L
  stable : ∀ (i : O) (D E : O → Signals A L) (h : ∀ j ≤ i, D j = E j)
    (R : Presentation (S.language D) i) (b : Books (Cond _ R) (Index τ)),
    apply i D R b = apply i E (S.adjust h R) (S.move h R b)

def Ready (H : S.Handler τ) (D : O → Signals A L) (i : O) (s : Signals A L) : Prop :=
  ∃ (R : Presentation (S.language D) i) (b : Books (Cond _ R) (Index τ)),
    s = H.apply i D R b

open scoped Classical

def next (H : S.Handler τ) (k : O) (E : O → Signals A L) : Signals A L :=
  if h : ∃ s, S.Ready H E (Ordinal.pred k) s then h.choose else empty

def run (H : S.Handler τ) := build (S.next H)

theorem stage (H : S.Handler τ) (reg : θ.IsRegular) (lt : ℵ₁ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ)
    (ht : CountableHeights (S.language (S.run H)) θ.ord)
    (levels : ∀ k < θ.ord, Lists τ (S.H k)) (labels : Lists τ (Set.univ : Set L))
    (hi : i < θ.ord) (cc : CC (S.language (S.run H)) i θ) :
    S.Ready H (S.run H) i (S.run H (Order.succ i)) := by
  obtain ⟨E,h,eq⟩ := build_spec (S.next H) (Order.succ i)
  have same (j) (hj : j ≤ i) : E j = S.run H j := h j (Order.lt_succ_iff.mpr hj)
  have cc' := S.cc_of_same same cc
  have ex : ∃ s, S.Ready H E i s := by
    obtain ⟨R,sz,_⟩ := alphabet reg (aleph0_lt_aleph_one.trans lt) le pow
      (shape_bounds (S.persistent E) lt (S.live E _) ht)
      levels labels (S.persistent E) hi.le cc'
    obtain ⟨b⟩ := choose_books lt le pow sz (R.chain cc')
    exact ⟨_,R,b,rfl⟩
  change S.run H (Order.succ i) = _ at eq
  simp [next,ex] at eq
  obtain ⟨R,b,hb⟩ := ex.choose_spec
  exact ⟨S.adjust same R,S.move same R b,eq.trans (hb.trans (H.stable _ _ _ same R b))⟩

end
end Moore.Iteration.Skeleton
