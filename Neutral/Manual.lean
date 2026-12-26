import Neutral.Books
import Moore.Builder

/-! The stage rule only reads these two families. Local coverage is
proved later, from the prefix master theorem. -/
namespace Moore.Iteration
open Continuum (Index Value)
open Continuum.BooleanTest (pull)
open Neutral.Local (LocalCatalog CoversWords)
open Moore.Traces Set Cardinal
noncomputable section

structure Manual (P K : Type) [Preorder P] where
  book : K → ℕ → Value P
  catalog : K → Table P

variable {θ τ : Cardinal.{0}} {P : Type} [Preorder P]

def Manual.Full (b : Manual P (Index τ)) : Prop :=
  CoversWords b.book ∧ LocalCatalog b.catalog

def Manual.checked (b : Manual P (Index τ)) (h : b.Full) : Neutral.Local.Books P τ :=
  ⟨b.book,b.catalog,h.1,h.2⟩

namespace Skeleton
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
variable (S : Skeleton A L B) {D E : O → Signals A L} {i : O}
variable (h : ∀ j ≤ i, D j = E j) (R : Presentation (S.language D) i)

def shift {K : Type} (b : Manual (Cond _ R) K) : Manual (Cond _ (S.adjust h R)) K where
  book k n := pull (S.forth h R) (b.book k n)
  catalog k t := pull (S.forth h R) (b.catalog k t)

theorem shift_ladder {K : Type} (b : Manual (Cond _ R) K) (l : K) :
    Ladder ((S.shift h R b).catalog l) ↔ Ladder (b.catalog l) := by
  refine ⟨fun ok => ?_,ladder_pull (S.forth h R)⟩
  have eq : (fun d => pull (S.back h R) ((S.shift h R b).catalog l d)) = b.catalog l :=
    funext fun _ => Value.ext fun _ => Iff.rfl
  exact eq ▸ ladder_pull (S.back h R) ok

theorem shift_full (b : Manual (Cond _ R) (Index τ)) (f : b.Full) :
    (S.shift h R b).Full := by
  refine ⟨?_,fun j => (S.shift_ladder h R b j).mpr (f.2.1 j),?_⟩
  · intro X p
    obtain ⟨q,l,j,t⟩ := f.1 (fun n => pull (S.back h R) (X n)) ((S.forth h R).proj p)
    exact ⟨⟨q.val⟩,l,j,fun n r hr => t n ⟨r.val⟩ hr⟩
  intro C good d p
  obtain ⟨q,l,j,t⟩ := f.2.2 _ (ladder_pull (S.back h R) good) d ((S.forth h R).proj p)
  exact ⟨⟨q.val⟩,l,j,fun a lim n x r hr => t a lim n x ⟨r.val⟩ hr⟩

structure Policy (τ : Cardinal.{0}) where
  apply : ∀ (i : O) (D : O → Signals A L) (R : Presentation (S.language D) i),
    Manual (Cond _ R) (Index τ) → Signals A L
  stable : ∀ (i : O) (D E : O → Signals A L) (h : ∀ j ≤ i, D j = E j)
    (R : Presentation (S.language D) i) (b : Manual (Cond _ R) (Index τ)),
    apply i D R b = apply i E (S.adjust h R) (S.shift h R b)

def Offer (H : S.Policy τ) (D : O → Signals A L) (i : O) (want : Prop) (s : Signals A L) : Prop :=
  ∃ (R : Presentation (S.language D) i) (b : Manual (Cond _ R) (Index τ)),
    s = H.apply i D R b ∧ (want → b.Full)

theorem send (H : S.Policy τ) (e : ∀ j ≤ i, D j = E j)
    {want : Prop} {s} (r : S.Offer H D i want s) : S.Offer H E i want s := by
  obtain ⟨R,b,eq,f⟩ := r
  exact ⟨S.adjust e R,S.shift e R b,eq.trans (H.stable _ _ _ e R b),
    fun a => S.shift_full e R b (f a)⟩

open scoped Classical

def prefer (H : S.Policy τ) (k : O) (D : O → Signals A L) : Signals A L :=
  if yes : ∃ s, S.Offer H D (Ordinal.pred k) True s then yes.choose
  else if raw : ∃ s, S.Offer H D (Ordinal.pred k) False s then raw.choose else empty

def schedule (H : S.Policy τ) := build (S.prefer H)

theorem preferred (H : S.Policy τ) (D : O → Signals A L) (i : O) (want : Prop)
    (ex : ∃ s, S.Offer H D i want s) : S.Offer H D i want (S.prefer H (Order.succ i) D) := by
  simp only [prefer,show Ordinal.pred (Order.succ i) = i from Ordinal.pred_add_one i]
  split
  · rename_i a
    obtain ⟨R,b,e,f⟩ := a.choose_spec
    exact ⟨R,b,e,fun _ => f trivial⟩
  rename_i no
  have nw : ¬want := by
    intro w
    obtain ⟨s,R,b,e,f⟩ := ex
    exact no ⟨s,R,b,e,fun _ => f w⟩
  have raw : ∃ s, S.Offer H D i False s := by
    obtain ⟨s,R,b,e,_⟩ := ex
    exact ⟨s,R,b,e,False.elim⟩
  rw [dite_eq_left raw]
  obtain ⟨R,b,e,_⟩ := raw.choose_spec
  exact ⟨R,b,e,fun w => (nw w).elim⟩

/-- The same recursive sequence works first without and then with
coverage. This avoids any circular appeal to properness. -/
theorem offered (H : S.Policy τ) (reg : θ.IsRegular) (lt : ℵ₁ < θ) (le : θ ≤ τ)
    (pow : τ ^ ℵ₀ ≤ τ)
    (ht : CountableHeights (S.language (S.schedule H)) θ.ord)
    (levels : ∀ k < θ.ord, Lists τ (S.H k)) (labels : Lists τ (Set.univ : Set L))
    (hi : i < θ.ord) (want : Prop) (models : want → Rich (S.language (S.schedule H)) i) :
    S.Offer H (S.schedule H) i want (S.schedule H (Order.succ i)) := by
  obtain ⟨E,h,eq⟩ := build_spec (S.prefer H) (Order.succ i)
  have same (j) (hj : j ≤ i) : E j = S.schedule H j := h j (Order.lt_succ_iff.mpr hj)
  have ex : ∃ s, S.Offer H (S.schedule H) i want s := by
    let F := S.language (S.schedule H)
    have hf : Persistent F := S.persistent _
    obtain ⟨R,sz⟩ := present hf (plan_bound F reg (aleph0_lt_aleph_one.trans lt) le pow
      (shape_bounds hf lt (S.live _ _) ht) levels labels hi.le)
    by_cases w : want
    · obtain ⟨b⟩ := Neutral.Local.books (Neutral.Local.of_rich R (models w)) (lt.le.trans le) pow sz
      exact ⟨_,R,⟨b.word,b.tables⟩,rfl,fun _ => ⟨b.words,b.rows⟩⟩
    exact ⟨_,R,⟨fun _ _ => ⊥,fun _ _ => ⊥⟩,rfl,fun a => (w a).elim⟩
  obtain ⟨s,hs⟩ := ex
  have alt := S.send H (fun j hj => (same j hj).symm) hs
  change S.schedule H (Order.succ i) = _ at eq
  rw [eq]
  exact S.send H same (S.preferred H E i want ⟨s,alt⟩)

end Skeleton
end
end Moore.Iteration
