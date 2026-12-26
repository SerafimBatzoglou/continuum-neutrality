import PaperII.HighRandomHahn

/-! # Countably many earlier predictor outputs

The Boolean values of a column's cylinders have exact maximizing cuts.
A single countable algebra in the generic fibres then suffices to run
the ordinary width argument there. The lookup itself is measurable on
the joint space for the earlier Boolean algebra.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

open Probability

section
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]

def Hit (a : ℕ → Ω → J) (W : J → Ω → Word) (Z : Ω → Word) (x : Ω) :=
  ∀ k, Probability.Eventually fun n => Agrees (ListStep.piece (Z x) k) (W (a n x) x)

theorem outputs [Countable J] (μ : @Measure Ω m) [IsFiniteMeasure μ] (hm : H ≤ m)
    (a : ℕ → Ω → J) (W : J → Ω → Word) (Z : Ω → Word)
    (ha : ∀ n j, MeasurableSet[H] {x | a n x = j})
    (hz : BitMeas H Z) (hw : ∀ j s, MeasurableSet (W j ⁻¹' cyl s))
    (T : ∀ (N : ℕ) j s, Threshold H μ N (W j ⁻¹' cyl s)) :
    ∀ᵐ x ∂μ, Hit a W Z x → ∃ i : ℕ × Piece,
      lookup (alive a (fun j s => (T i.1 j s).yes) x) i.2 = Z x := by
  let b (k n) (x : Ω) := (a n x,ListStep.piece (Z x) k)
  have hb (k n) (i : J × Piece) : MeasurableSet[H] {x | b k n x = i} := by
    obtain ⟨j,s⟩ := i
    have eq : {x | b k n x = (j,s)} =
        {x | a n x = j} ∩ {x | ListStep.piece (Z x) k = s} := by ext; simp [b]
    rw [eq]
    exact (ha _ _).inter (hz.pieces _ _)
  let B (i : J × Piece) := W i.1 ⁻¹' cyl i.2
  have ev := eventual_tests (μ := μ) (E := {x | Hit a W Z x}) (B := B) hm
    (fun N i => T N i.1 i.2) b hb (fun k _ h => h k)
  have wid : ∀ᵐ x ∂μ, ∀ N j, Width N {s | x ∈ (T N j s).yes} :=
    ae_all_iff.mpr fun N => ae_all_iff.mpr fun j =>
      word_width hm (W j) (hw j) (T N j)
  filter_upwards [ev,wid] with x good small
  intro h
  obtain ⟨N,l⟩ := good h
  obtain ⟨t,eq⟩ := extract (x := Z x) (width_alive (Y := fun j s => (T N j s).yes)
    a (small N)) l
  exact ⟨(N,t),eq⟩
end

end
end PaperII.HighRandom
