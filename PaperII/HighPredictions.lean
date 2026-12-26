import PaperII.HighPredColumn

/-! # The prediction premise in measurable fibres

Countable unions and intersections suffice because a single row of
the ladder is used at a time. -/
namespace PaperII.HighRandom
open Continuum Set Filter Neutral MeasureTheory Moore Moore.Reading Moore.PsiBool DBool Ordinal
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] {D : Data (Cond P X)} {p q : Cond P X} {δ : I}
    (t : Local.Traces P)
namespace ReadPred
open Continuum.Value (some_at all_at imp_at)

def bits (v : ℕ → Value (Cond P X)) (z : JointPoint P X) (k : ℕ) :=
  decide (z ∈ spot t (v k))

theorem bit (v : ℕ → Value (Cond P X)) (b : P) (k : ℕ) :
    Draw t b (v k) {z | bits t v z k = true} := by
  simpa only [bits,decide_eq_true_eq,ofPred_mem_eq] using drawn t (v k) b

theorem cylinder (v : ℕ → Value (Cond P X)) (b : P) (s : Piece) :
    ∃ u, Draw t b u (bits t v ⁻¹' Probability.cyl s) := by
  have single (i : Fin s.1) : ∃ u, Draw t b u {z | s.2 i = bits t v z i.val} := by
    cases e : s.2 i
    · refine ⟨(v i.val)ᶜ,?_⟩
      have h := (bit t v b i.val).compl
      rw [show {z | false = bits t v z i.val} = {z | bits t v z i.val = true}ᶜ by
        ext z; simp]
      exact h
    exact ⟨_,by simpa only [eq_comm (a := true)] using bit t v b i.val⟩
  choose u h using single
  have e : bits t v ⁻¹' Probability.cyl s = ⋂ i : Fin s.1, {z | s.2 i = bits t v z i.val} := by
    ext x
    rw [mem_iInter]
    rfl
  rw [e]
  exact ⟨_,Draw.all h⟩

theorem convertHit (e : Legal p D) (l : AtLimit δ)
    (a : ℕ → JointPoint P X → Iio δ)
    (v : Holds p (fun x => ∀ n : ℕ, x ∈ spot t (entry D (lv δ) n (lv (a n x).val)))) :
    Holds p (fun x => ∃ j, Hit a (fun i => bits t (guess D i.val j)) (bits t (out D δ)) x) := by
  have := (Branches.initial_countable δ).to_subtype
  have r := Draw.some fun j : ℕ => Draw.all fun k : ℕ =>
    Draw.some fun m : ℕ => Draw.all fun n : Ici m => Draw.all fun i : Iio δ =>
      (drawn t (entry D (lv δ) n.val (lv i.val)) p.stem).compl.sup
        ((bit t (out D δ) p.stem k).agree (bit t (guess D i.val j) p.stem k))
  have success := r.at_iff.mp (forced e l)
  unfold Holds at *
  filter_upwards [success,v] with G u b
  filter_upwards [u,b] with x w c
  intro m
  let y := (G,x)
  obtain ⟨j,h⟩ := mem_iUnion.mp (w m)
  refine ⟨j,fun k => ?_⟩
  have ev (i : Fin k) : ∀ᶠ n : ℕ in atTop,
      bits t (out D δ) y i.val = bits t (guess D (a n y).val j) y i.val := by
    obtain ⟨r,u⟩ := mem_iUnion.mp (mem_iInter.mp h i.val)
    refine eventually_atTop.mpr ⟨r,fun n d => ?_⟩
    have z := mem_iInter.mp (mem_iInter.mp u ⟨n,d⟩) (a n y)
    exact Bool.eq_iff_iff.mpr (z.resolve_left (fun f => f (c m n)))
  obtain ⟨r,u⟩ := eventually_atTop.mp (eventually_all.mpr ev)
  exact ⟨r,fun n d i => u n d i⟩

end ReadPred
open ReadPred

theorem predictions (t : Local.Traces P) {D : Data (Cond P X)} {p : Cond P X} (e : Legal p D) :
    ∃ (W : I → ℕ → JointPoint P X → Moore.Word) (K : I → ℕ → Piece → Value (Cond P X)),
      (∀ i j s, Draw t p.stem (K i j s) (W i j ⁻¹' Probability.cyl s)) ∧
      ∀ δ, AtLimit δ → ∃ (a : ℕ → JointPoint P X → Iio δ) (Z : JointPoint P X → Moore.Word),
        (∀ k i, MeasurableSet[earlier t p.stem D (Iio δ)] {x | a k x = i}) ∧
        (∀ k : ℕ, Draw t p.stem (cell D 6 (lv δ) k) {x | Z x k = true}) ∧
        Holds p (fun x => ∃ j, Hit a (fun i => W i.val j) Z x) := by
  choose K b using fun i j => cylinder t (guess D i j) p.stem
  refine ⟨fun i j => bits t (guess D i j),K,b,fun δ l => ?_⟩
  obtain ⟨a,m,w⟩ := indices t e l
  exact ⟨a,bits t (out D δ),m,bit t (out D δ) p.stem,convertHit t e l a w⟩

end
end PaperII.HighRandom
