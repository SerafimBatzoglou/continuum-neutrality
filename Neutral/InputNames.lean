import Neutral.Partitions
import Neutral.DependValue
/-! Product inputs in the regular-open algebra, with no support
restriction on the entire ladder system, stream, or writer. -/
namespace Neutral.Random
open Moore Moore.Reading Ordinal Set MeasureTheory
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

abbrev Lim := {i : I // AtLimit i}

structure Raw (μ : Measure Ω) where
  X : I → ℕ → B μ
  f : I → Split μ Piece
  C : ∀ d : Lim, ℕ → Split μ (Iio d.val)

def Raw.models (u : Raw μ) (N : Names Ω) : Prop :=
  (∀ i k, Represents (u.X i k) {x | N.Z.X x i k = true}) ∧
  (∀ i s, Represents ((u.f i).v s) {x | N.f x i = s}) ∧
  (∀ d n j, Represents ((u.C d n).v j)
    {x | N.Z.C x d.val.toOrd.val n = j.val.toOrd.val}) ∧
  ∀ (i : I), ¬ AtLimit i → ∀ x n, N.Z.C x i.toOrd.val n = 0

theorem Raw.exists_names (u : Raw μ) : ∃ N, u.models N := by
  choose X hx using fun i => sample_bits (u.X i)
  choose f hf using fun i => (u.f i).sample
  have localize (d : Lim) (n : ℕ) :
      ∃ t : Ω → Iio d.val, ∀ j, Represents ((u.C d n).v j) {x | t x = j} := by
    have : Countable (Iio d.val) := (Branches.initial_countable _).to_subtype
    obtain ⟨v,lv⟩ := (Check.limit_iff.mpr d.property).1
    have : Nonempty (Iio d.val) := ⟨v,lv⟩
    exact (u.C d n).sample
  choose L hL using localize
  let C (x : Ω) : LadderTable := fun η n =>
    if h : AtLimit (Check.index η) then (L ⟨Check.index η,h⟩ n x).val.toOrd.val else 0
  have row (x : Ω) (d : Lim) (n) :
      C x d.val.toOrd.val n = (L d n x).val.toOrd.val := by
    have e : Check.index d.val.toOrd.val = d.val :=
      ToType.mk.symm.injective (Subtype.ext (Check.index_val d.val.toOrd.property))
    unfold C
    rw [e,dite_eq_left d.property]
  have eq (x : Ω) (d : Lim) (n) (j : I) :
      C x d.val.toOrd.val n = j.toOrd.val ↔ (L d n x).val = j := by
    rw [row]
    exact ⟨fun h => ToType.mk.symm.injective (Subtype.ext h),fun h => by rw [h]⟩
  let Z : Probability.Input Ω := ⟨C,fun x i => X i x⟩
  have g : Z.full ≤ m := by
    apply Z.generated (fun i k => (hx i k).1)
    intro d l n j
    let t : Lim := ⟨d,l⟩
    change MeasurableSet {x | C x t.val.toOrd.val n = j.toOrd.val}
    simp only [eq]
    by_cases a : j < t.val
    · simpa only [Subtype.ext_iff] using (hL t n ⟨j,a⟩).1
    · rw [show {x | (L t n x).val = j} = ∅ by
        ext x; exact iff_of_false (fun e => a (e ▸ (L t n x).property)) (notMem_empty _)]
      exact MeasurableSet.empty
  refine ⟨⟨Z,g,fun x i => f i x,fun i s => (hf i s).1⟩,hx,hf,?_,?_⟩
  · intro d n j
    change Represents _ {x | C x d.val.toOrd.val n = j.val.toOrd.val}
    simp only [eq,← Subtype.ext_iff]
    exact hL d n j
  · intro i l x n
    have e : Check.index i.toOrd.val = i :=
      ToType.mk.symm.injective (Subtype.ext (Check.index_val i.toOrd.property))
    change C x i.toOrd.val n = _
    simp only [C,e,dite_eq_right l]

theorem Raw.supply (h : PhiTree.PFA) (u : Raw μ) :
    ∃ N, u.models N ∧ (N.guard μ)ᶜ ⊔ N.answer μ = ⊤ := by
  obtain ⟨N,s⟩ := u.exists_names
  exact ⟨N,s,top_unique ((dependence_top h μ).ge.trans (iInf_le _ N))⟩
end
end Neutral.Random
