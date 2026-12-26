import Neutral.Atoms
import Neutral.Tower
/-! Measurable input algebras and countable support of threshold tests. -/
namespace Neutral.Probability
open Moore Moore.Reading MeasureTheory MeasurableSpace Set
open scoped Classical
noncomputable section
variable {Ω : Type*}

structure Input (Ω : Type*) where
  C : Ω → LadderTable
  X : Ω → Stream

namespace Input
variable (R : Input Ω)

def generators (S : Set I) : Set (Set Ω) :=
  {E | (∃ i ∈ S, ∃ k, E = {x | R.X x i k = true}) ∨
      ∃ d, AtLimit d ∧ ∃ k, ∃ j : I, E = {x | R.C x d.toOrd.val k = j.toOrd.val}}

abbrev full := generateFrom (R.generators univ)
abbrev earlier (δ : I) := generateFrom (R.generators (Iio δ))

theorem restricted (δ) : R.earlier δ ≤ R.full := by
  apply generateFrom_le
  rintro E (⟨i,_,k,rfl⟩|c)
  · exact measurableSet_generateFrom (.inl ⟨i,mem_univ _,k,rfl⟩)
  · exact measurableSet_generateFrom (.inr c)

theorem generated {m : MeasurableSpace Ω}
    (x : ∀ i, BitMeas m (fun y => R.X y i))
    (c : ∀ i, AtLimit i → ∀ n, ∀ j : I, MeasurableSet[m] {y | R.C y i.toOrd.val n = j.toOrd.val}) :
    R.full ≤ m := by
  apply generateFrom_le
  rintro E (⟨i,_,k,rfl⟩|⟨i,l,n,j,rfl⟩)
  · exact x i k
  · exact c i l n j

theorem current (δ : I) : BitMeas R.full (fun x => R.X x δ) :=
  fun k => measurableSet_generateFrom (.inl ⟨δ,mem_univ _,k,rfl⟩)

theorem support {E : Set Ω} (h : MeasurableSet[R.full] E) :
    ∃ i : I, ∀ δ > i, MeasurableSet[R.earlier δ] E := by
  unfold full at h
  induction E,h using generateFrom_induction with
  | hC E e _ =>
    rcases e with ⟨i,_,k,rfl⟩|c
    · exact ⟨i,fun _ l => measurableSet_generateFrom (.inl ⟨i,l,k,rfl⟩)⟩
    · exact ⟨Syntax.firstLimit,fun _ _ => measurableSet_generateFrom (.inr c)⟩
  | empty => exact ⟨Syntax.firstLimit,fun δ _ => @MeasurableSet.empty Ω (R.earlier δ)⟩
  | compl E _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,fun _ l => (hi _ l).compl⟩
  | iUnion f _ ih =>
    choose i hi using ih
    obtain ⟨b,hb⟩ := Reading.bound (countable_range i)
    exact ⟨b,fun _ l => MeasurableSet.iUnion fun n =>
      hi n _ ((hb _ ⟨n,rfl⟩).trans l)⟩

theorem close {J : Type*} [Countable J] (A : I → J → Set Ω)
    (h : ∀ i j, MeasurableSet[R.full] (A i j)) :
    ∃ b : I → I, ∀ δ, (∀ i < δ, b i < δ) →
      ∀ i < δ, ∀ j, MeasurableSet[R.earlier δ] (A i j) := by
  choose i hi using fun k j => R.support (h k j)
  choose b hb using fun k => Reading.bound (countable_range (i k))
  exact ⟨b,fun δ l k hk j => hi k j δ ((hb k _ ⟨j,rfl⟩).trans (l k hk))⟩

theorem above (b : I → I) (i : I) :
    ∃ δ, i < δ ∧ AtLimit δ ∧ ∀ k < δ, b k < δ := by
  obtain ⟨δ,h,l⟩ := Branches.closure_point
    (fun k => max (b k) (ListStep.Tower.next k)) (countable_singleton i)
  have gt : i < δ := h _ (mem_singleton _)
  exact ⟨δ,gt,Check.limit_iff.mp ⟨⟨i,gt⟩,fun k hk =>
    ⟨_,ListStep.Tower.next_high k,(max_lt_iff.mp (l k hk)).2⟩⟩,
    fun k hk => (max_lt_iff.mp (l k hk)).1⟩

def atIndex (δ : I) (z : Iio δ) (n : ℕ) (x : Ω) : Iio δ :=
  if h : ∃ i : Iio δ, R.C x δ.toOrd.val n = i.val.toOrd.val then h.choose else z

theorem index_ok {δ : I} (z : Iio δ) {n : ℕ} {x : Ω} {i : Iio δ}
    (h : R.C x δ.toOrd.val n = i.val.toOrd.val) : R.atIndex δ z n x = i := by
  have a : ∃ i : Iio δ, R.C x δ.toOrd.val n = i.val.toOrd.val := ⟨i,h⟩
  rw [atIndex,dite_eq_left a]
  exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext (a.choose_spec.symm.trans h)))

theorem index_meas {δ : I} (l : AtLimit δ) (z : Iio δ) (n : ℕ) (i : Iio δ) :
    MeasurableSet[R.earlier δ] {x | R.atIndex δ z n x = i} := by
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  let B (j : Iio δ) := {x | R.C x δ.toOrd.val n = j.val.toOrd.val}
  have m (j) : MeasurableSet[R.earlier δ] (B j) :=
    measurableSet_generateFrom (.inr ⟨δ,l,n,j.val,rfl⟩)
  have eq : {x | R.atIndex δ z n x = i} =
      B i ∪ ⋃ (_ : z = i), (⋃ j, B j)ᶜ := by
    ext x
    constructor
    · intro h
      by_cases a : x ∈ ⋃ j, B j
      · obtain ⟨j,hj⟩ := mem_iUnion.mp a
        have e := (R.index_ok z (i := j) (n := n) (x := x) hj).symm.trans h
        exact .inl (e ▸ hj)
      · have k : ¬∃ j : Iio δ, R.C x δ.toOrd.val n = j.val.toOrd.val := fun e => a (mem_iUnion.mpr e)
        change R.atIndex δ z n x = i at h
        rw [atIndex,dite_eq_right k] at h
        exact .inr (mem_iUnion.mpr ⟨h,a⟩)
    · rintro (a|b)
      · exact R.index_ok z a
      obtain ⟨e,h⟩ := mem_iUnion.mp b
      have k : ¬∃ j : Iio δ, R.C x δ.toOrd.val n = j.val.toOrd.val := fun t => h (mem_iUnion.mpr t)
      exact (dite_eq_right k).trans e
  rw [eq]
  exact (m i).union (MeasurableSet.iUnion fun _ => (MeasurableSet.iUnion m).compl)

end Input
end
end Neutral.Probability
