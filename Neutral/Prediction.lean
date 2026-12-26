import Neutral.Past

/-! Conditional atoms from predictions. For every index in the closed
unbounded set of closure points, the whole success event is covered
modulo null sets by countably many outputs measurable for the earlier
inputs. No regularity of a random-product index appears here. -/
namespace Neutral.Probability
open Moore Moore.Reading MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

theorem written {w : ℕ → Piece} {z : Word} (h : Writes w z) (j k : ℕ) :
    Eventually (fun n => Agrees (ListStep.piece (column z j) k) (column (pad (w n)) j)) := by
  obtain ⟨⟨m,b⟩,len⟩ := h
  have all (i : Fin k) : ∀ᶠ n in Filter.atTop, Nat.pair j i.val < (w n).1 :=
    Filter.eventually_atTop.mpr (len _)
  obtain ⟨l,hl⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr all)
  refine ⟨max m l,fun n hn i => ?_⟩
  exact (agrees_pad (b n (max_le_iff.mp hn).1) (hl n (max_le_iff.mp hn).2 i)).symm

namespace Input
variable {Ω : Type*} (R : Input Ω) (f : Ω → Writer)
def W (i : I) (j : ℕ) (x : Ω) : Word := column (pad (f x i)) j

def Success (δ : I) (j : ℕ) : Set Ω :=
  {x | ∃ (L : ℕ → Iio δ) (z : Word),
    (∀ n, (L n).val.toOrd.val = R.C x δ.toOrd.val n) ∧
    Writes (fun n => f x (L n).val) z ∧ R.X x δ = column z j}

theorem prediction_success {δ : I} (l : AtLimit δ) {x : Ω} (g : GoodLadder (R.C x))
    {z : Stream} (p : Prediction (R.C x) (R.X x) (f x) z) :
    x ∈ ⋃ j, R.Success f δ j := by
  obtain ⟨⟨L,e,a⟩,j,hj⟩ := p δ l
  have lo (n) : L n < δ := Ordinal.ToType.mk.symm.lt_iff_lt.mp
    ((e n).trans_lt ((g _ δ.toOrd.property l).2.1 n))
  exact mem_iUnion.mpr ⟨j,fun n => ⟨L n,lo n⟩,z δ,e,a,hj⟩

variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem W_meas (hf : ∀ i s, MeasurableSet {x | f x i = s}) (i : I) (j : ℕ) :
    BitMeas m (W f i j) := by
  intro k
  have e : {x | W f i j x k = true} =
      ⋃ s : Piece, ⋃ (_ : column (pad s) j k = true), {x | f x i = s} := by
    ext x; simp [W]
  rw [e]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hf i s

abbrev Requests := ℕ × ℕ × Piece

def Listed (μ : @Measure Ω m) (δ : I) : Prop :=
  ∃ F : Requests → Ω → Word, (∀ i, BitMeas (R.earlier δ) (F i)) ∧
    ∀ᵐ x ∂μ, x ∈ ⋃ j, R.Success f δ j → ∃ i, F i x = R.X x δ

theorem listing (μ : Measure Ω) [IsFiniteMeasure μ] (hm : R.full ≤ m)
    (hf : ∀ i s, MeasurableSet {x | f x i = s}) :
    ∃ b : I → I, ∀ δ, AtLimit δ → (∀ i < δ, b i < δ) → R.Listed f μ δ := by
  let T := fun (i : I) (j N : ℕ) (s : Piece) =>
    Classical.choice (threshold (μ := μ) hm N (W f i j ⁻¹' cyl s))
  let Y := fun i (u : Requests) => (T i u.1 u.2.1 u.2.2).yes
  obtain ⟨b,hb⟩ := R.close Y (fun _ _ => Threshold.meas _)
  refine ⟨b,?_⟩
  intro δ l h
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  obtain ⟨z,hz⟩ := (Check.limit_iff.mpr l).1
  let a := R.atIndex δ ⟨z,hz⟩
  have each (j : ℕ) : ∃ F : ℕ × Piece → Ω → Word, (∀ i, BitMeas (R.earlier δ) (F i)) ∧
      ∀ᵐ x ∂μ, x ∈ R.Success f δ j → ∃ i, F i x = R.X x δ := by
    refine atom_list (μ := μ) hm (R.restricted δ) (fun i : Iio δ => W f i.val j) a
      (fun x => R.X x δ) (fun i => W_meas f hf i.val j) (R.index_meas l _) (R.current δ)
      (fun N i s => T i.val j N s) (fun N i s => hb δ h i.val i.property (j,N,s)) ?_
    rintro k x ⟨L,w,e,ok,v⟩
    have eq (n) : a n x = L n := R.index_ok _ (e n).symm
    simp only [eq,v]
    exact written ok j k
  choose F meas good using each
  refine ⟨fun u => F u.1 u.2,fun u => meas _ _,?_⟩
  filter_upwards [ae_all_iff.mpr good] with x hx
  intro y
  obtain ⟨j,hj⟩ := mem_iUnion.mp y
  obtain ⟨i,hi⟩ := hx j hj
  exact ⟨(j,i),hi⟩

theorem from_prediction (μ : Measure Ω) [IsFiniteMeasure μ] (hm : R.full ≤ m)
    (hf : ∀ i s, MeasurableSet {x | f x i = s})
    (success : ∀ᵐ x ∂μ, GoodLadder (R.C x) ∧ ∃ z, Prediction (R.C x) (R.X x) (f x) z)
    (i : I) :
    ∃ δ > i, AtLimit δ ∧ ∃ F : Requests → Ω → Word,
      (∀ t, BitMeas (R.earlier δ) (F t)) ∧ ∀ᵐ x ∂μ, ∃ t, F t x = R.X x δ := by
  obtain ⟨b,h⟩ := R.listing f μ hm hf
  obtain ⟨δ,gt,lim,cl⟩ := above b i
  obtain ⟨F,a,k⟩ := h δ lim cl
  refine ⟨δ,gt,lim,F,a,?_⟩
  filter_upwards [success,k] with x hx hk
  obtain ⟨g,z,p⟩ := hx
  exact hk (R.prediction_success f lim g p)

end Input
end
end Neutral.Probability
