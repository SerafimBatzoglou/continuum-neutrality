import Neutral.FewRich
/-! Ordered finite domains with common entries. We need small
comparison probabilities only across the two disjoint petals. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}
open Cardinal Moore.Branches
abbrev Entry (X : Type) := X × ℕ × ℕ

def Fits (T : NamedTree (Condition μ) X) (lab : X ↪ Level) (a : ℝ)
    (s t : Finset (Entry X)) :=
  ∀ x ∈ s, x ∉ t → ∀ y ∈ t, x.1 ≠ y.1 ∧
    (lab y.1 < lab x.1 ∨ cost T x.1 y.1 < a)

theorem avoid {s : I → Finset (Entry X)} {R : Set (Entry X)}
    (dis : ∀ i j, i ≠ j → ∀ x ∈ s i, x ∈ s j → x ∈ R)
    {B : Set X} (sm : B.Countable) :
    ∀ᶠ i in (cocountable : Filter I), ∀ x ∈ s i, x ∉ R → x.1 ∉ B := by
  let D := {i | ∃ x ∈ s i, x ∉ R ∧ x.1 ∈ B}
  have c : D.Countable := by
    choose f h using fun i : D => i.property
    have inj : Function.Injective f := by
      intro i j e
      by_contra n
      exact (h i).2.1 (dis _ _ (fun a => n (Subtype.ext a)) _ (h i).1
        (by rw [e]; exact (h j).1))
    have small : (B ×ˢ (univ : Set (ℕ × ℕ))).Countable := sm.prod countable_univ
    have b : (univ : Set D).Countable := by
      apply (small.preimage inj).mono
      exact fun i _ => ⟨(h i).2.2,trivial⟩
    exact countable_coe_iff.mp (countable_univ_iff.mp b)
  have a := eventually_cocardinal_notMem_of_card_lt (hreg := isRegular_aleph_one)
    (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr c))
  exact a.mono fun _ t x u v w => t ⟨x,u,v,w⟩

theorem near (h : T.SmallChains) (U : Ultrafilter I) (s : I → Finset (Entry X)) {m : ℕ}
    (len : ∀ i, (s i).card = m) {a : ℝ} (k : 0 < a) :
    ∃ B : Set X, B.Countable ∧ ∀ x ∉ B,
      ∀ᶠ i in (U : Filter I), ∀ y ∈ s i, μ.real (area T x y.1) < a := by
  let f (j : Fin m) (i) := ((Finset.equivFinOfCardEq (len i)).symm j).val.1
  let Z (j : Fin m) := {x | ∀ᶠ i in (U : Filter I), a ≤ μ.real (area T x (f j i))}
  refine ⟨⋃ j, Z j,countable_iUnion (fun j => few_rich h U (f j) k),fun x v => ?_⟩
  have e : ∀ᶠ i in (U : Filter I), ∀ j, μ.real (area T x (f j i)) < a := by
    apply eventually_all.mpr
    intro j
    by_contra! bad
    exact v (mem_iUnion.mpr ⟨j,bad⟩)
  refine e.mono fun i l y d => ?_
  have r := l (Finset.equivFinOfCardEq (len i) ⟨y,d⟩)
  simpa [f] using r

theorem compatible_pair [Uncountable I] (h : T.SmallChains) (lab : X ↪ Level)
    (s : I → Finset (Entry X)) {m : ℕ} (len : ∀ i, (s i).card = m)
    {a : ℝ} (k : 0 < a) :
    ∃ i j, i ≠ j ∧ Fits T lab a (s i) (s j) ∧ Fits T lab a (s j) (s i) := by
  obtain ⟨R,t,d,w⟩ := Continuum.Delta.finite_system (fun i : I => (s i : Set (Entry X)))
    (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable I)) (fun i => (s i).finite_toSet)
  have : Uncountable t := aleph0_lt_mk_iff.mp w
  let b (i : t) := s i.val
  have dis (i j : t) (n : i ≠ j) (x) (u : x ∈ b i) (v : x ∈ b j) : x ∈ R :=
    d.2 _ i.property _ j.property (fun e => n (Subtype.ext e)) ⟨u,v⟩
  have : (cocountable : Filter t).NeBot := by
    have r : ℵ₁ ≤ #(univ : Set t) := by rw [mk_univ]; exact aleph_one_le_iff.mpr w
    simpa using (cocardinal_inf_principal_neBot_iff (hreg := isRegular_aleph_one)).mpr r
  let U := Ultrafilter.of (cocountable : Filter t)
  have low : (U : Filter t) ≤ cocountable := Ultrafilter.of_le (cocountable : Filter t)
  obtain ⟨Z,c,sm⟩ := near h U b (fun i => len i.val) k
  obtain ⟨p⟩ : Nonempty t := inferInstance
  have cr : R.Countable := ((b p).countable_toSet).mono (d.1 _ p.property)
  let L := ⋃ x ∈ R, lab ⁻¹' Iic (lab x.1)
  have cl : L.Countable := cr.biUnion fun _ _ =>
    (segment_countable _).preimage lab.injective
  obtain ⟨i,u⟩ := ((avoid dis (cl.union c)).filter_mono low).exists
  let D := ⋃ x ∈ (b i : Set (Entry X)), insert x.1 (T.preds x.1)
  have cd : D.Countable := (b i).countable_toSet.biUnion fun x _ =>
    (T.countable_preds (Condition.ccc μ) _).insert _
  have hit : ∀ᶠ j in (U : Filter t), ∀ x ∈ b i, x ∉ R →
      ∀ y ∈ b j, μ.real (area T x.1 y.1) < a := by
    apply (eventually_all_finset _).mpr
    intro x o
    by_cases l : x ∈ R
    · exact Eventually.of_forall fun _ g => (g l).elim
    exact (sm x.1 (fun v => u x o l (.inr v))).mono fun _ f _ => f
  have ne := (eventually_cocardinal_ne (hreg := isRegular_aleph_one) i).filter_mono low
  obtain ⟨j,⟨n,v⟩,f⟩ := ((ne.and ((avoid dis (cl.union cd)).filter_mono low)).and hit).exists
  have cross (x) (o : x ∈ b i) (xr : x ∉ R) (y) (p : y ∈ b j) (yr : y ∉ R) :
      x.1 ≠ y.1 ∧ cost T x.1 y.1 < a := by
    have z : y.1 ∉ insert x.1 (T.preds x.1) := fun w =>
      v y p yr (.inr (mem_iUnion₂.mpr ⟨x,o,w⟩))
    exact ⟨fun e => z (.inl e.symm),(cost_eq (fun e => z (.inr e))).trans_lt (f x o xr y p)⟩
  refine ⟨i.val,j.val,fun e => n (Subtype.ext e.symm),?_,?_⟩
  · intro x o h y p
    have xr : x ∉ R := fun l => h (d.1 _ j.property l)
    by_cases yr : y ∈ R
    · have l : lab y.1 < lab x.1 :=
        lt_of_not_ge fun g => u x o xr (.inl (mem_iUnion₂.mpr ⟨y,yr,g⟩))
      exact ⟨fun e => l.ne (congrArg lab e.symm),.inl l⟩
    exact (cross x o xr y p yr).imp_right Or.inr
  intro y p h x o
  have yr : y ∉ R := fun l => h (d.1 _ i.property l)
  by_cases xr : x ∈ R
  · have l : lab x.1 < lab y.1 :=
      lt_of_not_ge fun g => v y p yr (.inl (mem_iUnion₂.mpr ⟨x,xr,g⟩))
    exact ⟨fun e => l.ne (congrArg lab e.symm),.inl l⟩
  obtain ⟨z,t⟩ := cross x o xr y p yr
  exact ⟨z.symm,.inr ((cost_flip ..).trans_lt t)⟩

end
end Neutral.Random
