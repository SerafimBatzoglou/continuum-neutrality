import Neutral.LocalEvents
namespace Neutral.Random
open Moore Moore.Reading Moore.Game Ordinal MeasureTheory Set Compact
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (C : Ω → LadderTable) {δ : I}

omit [IsFiniteMeasure μ] in
theorem allows_meas (P : Plan δ) (ok : ∀ᵐ x ∂μ, LadderAt (C x) δ.toOrd.val)
    (u : ∀ n, ∀ i : I, MeasurableSet {x | C x δ.toOrd.val n = i.toOrd.val}) (j : ℕ) :
    NullMeasurableSet {x | P.allows j (C x)} μ := by
  let e := P.e
  let V := fun n k => {x | trial e (C x) n k}
  have meas (n k) : MeasurableSet (V n k) := by
    have z : V n k = (⋃ j ≤ k, {x | C x δ.toOrd.val n = (e j).val.toOrd.val}) ∩
        (⋃ m ≤ k, ⋃ j, ⋃ (_ : (e n).val ≤ (e j).val), {x | C x δ.toOrd.val m = (e j).val.toOrd.val}) := by
      ext; simp [V,trial]
    rw [z]
    exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => u n _).inter
      (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => u m _)
  apply (MeasurableSet.iInter (fun n => meas n (P.budget j n))).nullMeasurableSet.congr
  filter_upwards [ok] with x hx
  simp [Plan.allows,V,e,hx]

def MeasScheme (C : Ω → LadderTable) (μ : Measure Ω) (η : O) :=
  ∃ U : ℕ → Set Ω, Monotone U ∧ (∀ j, NullMeasurableSet (U j) μ) ∧ (∀ᵐ x ∂μ, ∃ n, x ∈ U n) ∧
    ∀ n (ι : Type) (e : ι → Ω), (∀ i, e i ∈ U n) → Row (C ∘ e) η

theorem meas_scheme (h : law μ C) (e : Entries C) (η : O) (v : ValidIndex η) : MeasScheme C μ η := by
  let δ : I := ToType.mk ⟨η,v.1⟩
  have u : δ.toOrd.val = η := by simp [δ,ToType.toOrd]
  have l : AtLimit δ := by unfold AtLimit; rw [u]; exact v.2
  have ok : ∀ᵐ x ∂μ, LadderAt (C x) δ.toOrd.val := u.symm ▸ h η v
  obtain ⟨P,hP⟩ := capture μ C l ok (e δ l)
  refine ⟨fun n => {x | P.allows n (C x)},fun _ _ t _ w => P.increasing t w,?_,hP,?_⟩
  · intro j
    exact allows_meas μ C P ok (e δ l) j
  intro n ι f g
  rw [← u]
  exact P.row (t := n) g


structure Bank (C : Ω → LadderTable) (μ : Measure Ω) where
  U : O → ℕ → Set Ω
  mono : ∀ η, Monotone (U η)
  row : ∀ η n (ι : Type) (f : ι → Ω), (∀ i, f i ∈ U η n) → Row (C ∘ f) η
  meas : ∀ η, ValidIndex η → ∀ n, NullMeasurableSet (U η n) μ
  cover : ∀ η, ValidIndex η → ∀ᵐ x ∂μ, ∃ n, x ∈ U η n

theorem bank (h : law μ C) (e : Entries C) : Nonempty (Bank C μ) := by
  let U (η : O) (n : ℕ) := if v : ValidIndex η then (meas_scheme μ C h e η v).choose n else ∅
  have good (η) (v : ValidIndex η) : Monotone (U η) ∧ (∀ j, NullMeasurableSet (U η j) μ) ∧ (∀ᵐ x ∂μ, ∃ n, x ∈ U η n) ∧
      ∀ n (ι : Type) (f : ι → Ω), (∀ i, f i ∈ U η n) → Row (C ∘ f) η := by
    simp only [U,dite_eq_left v]
    exact (meas_scheme μ C h e η v).choose_spec
  have mono (η) : Monotone (U η) := by
    by_cases v : ValidIndex η
    · exact (good η v).1
    simp only [U,dite_eq_right v]
    exact monotone_const
  have row (η) (n : ℕ) (ι : Type) (f : ι → Ω) (g : ∀ i, f i ∈ U η n) :
      Row (C ∘ f) η := by
    by_cases v : ValidIndex η
    · exact (good η v).2.2.2 n ι f g
    have bad (i : ι) : False := by simpa only [U,dite_eq_right v,mem_empty_iff_false] using g i
    refine ⟨fun i => (bad i).elim,fun k => finite_empty.subset ?_,fun _ _ => ⟨0,fun i => (bad i).elim⟩⟩
    rintro _ ⟨i,_⟩
    exact (bad i).elim

  exact ⟨U,mono,row,fun η v => (good η v).2.1,fun η v => (good η v).2.2.1⟩

def Bank.request (P : Bank C μ) (r : Word) : Request := ⟨Ω,C,fun _ => r,P.U,P.mono,P.row⟩

omit [IsFiniteMeasure μ] in
theorem Bank.live {a b c : O} (P : Bank C μ) (r : Word) (S : Solution (P.request μ C r) a b c)
    {δ : I} (l : Limit δ) :
    (∀ n, NullMeasurableSet (α := Ω) ((P.request μ C r).live a b (S.chain.node δ) n) μ) ∧
    (∀ᵐ x : Ω ∂μ, ∃ n, x ∈ (P.request μ C r).live a b (S.chain.node δ) n) := by
  obtain ⟨j,k,o,q⟩ := S.indices δ l
  refine ⟨fun n => (P.meas _ j n).inter ((P.meas _ k n).inter
    ((P.meas _ o n).inter (P.meas _ q n))),?_⟩
  filter_upwards [P.cover _ j,P.cover _ k,P.cover _ o,P.cover _ q] with x hj hk ho hq
  obtain ⟨t,ht⟩ := hj
  obtain ⟨v,hv⟩ := hk
  obtain ⟨s,hs⟩ := ho
  obtain ⟨w,hw⟩ := hq
  exact ⟨max (max t v) (max s w),P.mono _ (by omega) ht,P.mono _ (by omega) hv,
    P.mono _ (by omega) hs,P.mono _ (by omega) hw⟩

end
end Neutral.Random
