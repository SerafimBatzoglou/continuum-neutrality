import Moore.SmallSupports

/-!
# Bookkeeping at a prescribed regular length

A raw list of graph entries and labels does not depend on the plan.
Consequently we can schedule all lists and reserve cofinally many
additional coordinates before any terms in the plan have been chosen.
-/

namespace Moore.FS

open Set Cardinal
open Continuum (Index CCC Value)
open Continuum.Iteration.ListName (prod option)

variable {τ : Cardinal.{0}} {I X L : Type}

def Repeats (book : Index τ → Option (Word (Index τ) X L)) :=
  ∀ w, ∀ a : Index τ, ∃ b ≥ a, book b = w

theorem schedule (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₁ = τ) (hx : #X ≤ τ) (hl : #L ≤ τ) :
    ∃ book : Index τ → Option (Word (Index τ) X L), Repeats book ∧
      τ ≤ #{i | book i = none} := by
  classical
  have h := aleph0_lt_aleph_one.le.trans inf
  have sz := word_bound inf pow (mk_ord_toType τ).le hx hl
  obtain ⟨e⟩ : Nonempty ((Option (Word (Index τ) X L) × Index τ) ↪ Index τ) :=
    (le_def _ _).mp ((prod h (option h sz) (mk_ord_toType _).le).trans_eq
      (mk_ord_toType _).symm)
  let book := Function.extend e Prod.fst (fun _ => none)
  have eq (w b) : book (e (w,b)) = w := e.injective.extend_apply _ _ _
  refine ⟨book,?_,?_⟩
  · intro w a
    have ex : ∃ b, a ≤ e (w,b) := by
      by_contra! no
      let f : Index τ → Iio a := fun b => ⟨e (w,b),no b⟩
      have inj : Function.Injective f := fun _ _ he =>
        congrArg Prod.snd (e.injective (congrArg Subtype.val he))
      exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
    obtain ⟨b,hb⟩ := ex
    exact ⟨_,hb,eq w b⟩
  · let f : Index τ → {i | book i = none} := fun b => ⟨e (none,b),eq _ _⟩
    have inj : Function.Injective f := fun _ _ he =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val he))
    exact (mk_ord_toType _).ge.trans (mk_le_of_injective inj)

theorem all_names (reg : τ.IsRegular) (lt : ℵ₁ < τ) (hl : #L ≤ ℵ₁)
    {book : Index τ → Option (Word (Index τ) X L)} (repeatAll : Repeats book)
    {D : Plan (Index τ) X} (cc : CCC (Cond D univ))
    (x : L → Value (Cond D univ)) (a : Index τ) :
    ∃ i ≥ a, ∃ w, book i = some w ∧ used w ⊆ Iio i ∧
      ∀ l p, (x l).atCond p ↔ (readWord D (Iio i) w l).atCond (restrictTo (closed_below D i) p) := by
  obtain ⟨w,_,rfl⟩ := word_for cc hl x
  have nco : ¬IsCofinal (used w) := by
    intro co
    have h := Order.cof_le co
    rw [Ordinal.cof_toType,reg.cof_ord] at h
    exact lt.not_ge (h.trans (used_bound _))
  unfold IsCofinal at nco
  push Not at nco
  obtain ⟨b,hb⟩ := nco
  obtain ⟨i,hi,he⟩ := repeatAll (some w) (max a b)
  have inc : used w ⊆ Iio i := fun _ h => (hb _ h).trans_le ((le_max_right _ _).trans hi)
  exact ⟨i,(le_max_left _ _).trans hi,w,he,inc,
    read_restrict (closed_below D i) (subset_univ _) inc⟩

theorem names_bound (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₁ = τ) (hi : #I ≤ τ) (hx : #X ≤ τ)
    (hl : #L ≤ ℵ₁) [LinearOrder I] {D : Plan I X} {A : Set I} (cc : CCC (Cond D A)) :
    #(L → Value (Cond D A)) ≤ τ := by
  have surj : Function.Surjective (readWord (L := L) D A) := by
    intro x
    obtain ⟨w,_,e⟩ := word_for cc hl x
    exact ⟨w,e⟩
  exact (mk_le_of_surjective surj).trans (word_bound inf pow hi hx (hl.trans inf))

variable [LinearOrder I]

/-- Local positive terms are countably many finite graphs for each pair.
They need not be supplied before the strict prefix is known. -/
structure Rules (X : Type) (i : I) where
  terms : X → X → Set (Graph I X)
  before : ∀ x y, ∀ g ∈ terms x y, On (Iio i) g
  nice : ∀ x y, (terms x y).Countable ∧ ∀ g ∈ terms x y, g.Finite

def assemble (r : ∀ i : I, Rules X i) : Plan I X where
  terms i := (r i).terms
  early i := (r i).before

theorem assembled_nice (r : ∀ i : I, Rules X i) : Nice (assemble r) := fun i => (r i).nice

theorem build [WellFoundedLT I] (book : I → Option (Word I X L))
    (next : ∀ i : I, Option (Word I X L) → (∀ j : I, j < i → Rules X j) → Rules X i) :
    ∃ r : ∀ i : I, Rules X i, Nice (assemble r) ∧
      ∀ i, r i = next i (book i) (fun j _ => r j) := by
  let r := wellFounded_lt.fix (C := fun i : I => Rules X i) (fun i => next i (book i))
  exact ⟨r,assembled_nice r,fun i => WellFounded.fix_eq _ _ _⟩

/-- Generate rules from an arbitrary downward closed legality test on
the prefix. A grant is sound, and every legal pair can be granted after
strengthening. This works for countable as well as specializing steps. -/
theorem choose_rules (D : Plan I X) (i : I) (cc : CCC (Cond D (Iio i)))
    (legal : Cond D (Iio i) → X → X → Prop)
    (down : ∀ {p q x y}, q ≤ p → legal p x y → legal q x y) :
    ∃ r : Rules X i, ∀ x y,
      (∀ p : Cond D (Iio i), (∃ g ∈ r.terms x y, g ⊆ p.graph) → legal p x y) ∧
      (∀ p : Cond D (Iio i), legal p x y → ∃ q ≤ p, ∃ g ∈ r.terms x y, g ⊆ q.graph) := by
  choose t sub anti pred using fun x y => Continuum.antichain {p | legal p x y}
  let r : Rules X i := {
    terms x y := Cond.graph '' t x y
    before := by
      rintro x y _ ⟨p,_,rfl⟩
      exact p.dom
    nice := by
      intro x y
      refine ⟨(cc _ (anti x y)).image _,?_⟩
      rintro _ ⟨p,_,rfl⟩
      exact p.fin }
  refine ⟨r,fun x y => ⟨?_,?_⟩⟩
  · rintro p ⟨_,⟨q,hq,rfl⟩,inc⟩
    exact down (show p ≤ q from inc) (sub _ _ hq)
  · intro p hp
    obtain ⟨q,hq,s,u,v⟩ := pred x y p hp
    exact ⟨s,u,q.graph,⟨q,hq,rfl⟩,v⟩

end Moore.FS
