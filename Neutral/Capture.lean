import Neutral.Rows
import Neutral.Tight
/-! A table of ground-model finite coordinate and cofinality bounds.
The test is stated by finite searches and applies to new paths too. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set MeasureTheory
noncomputable section

variable {δ : I} {Ω : Type*}

def Enumerates (e : ℕ → Iio δ) := Function.Surjective e

def trial (e : ℕ → Iio δ) (C : LadderTable) (n k : ℕ) : Prop :=
  (∃ j ≤ k, C δ.toOrd.val n = (e j).val.toOrd.val) ∧
    ∃ m ≤ k, ∃ j, (e n).val ≤ (e j).val ∧ C δ.toOrd.val m = (e j).val.toOrd.val

theorem ordinal_below {ξ : O} (h : ξ < δ.toOrd.val) :
    ∃ i : Iio δ, i.val.toOrd.val = ξ := by
  let i : I := ToType.mk ⟨ξ,h.trans δ.toOrd.property⟩
  have e : i.toOrd.val = ξ := by simp [i,ToType.toOrd]
  exact ⟨⟨i,ToType.mk.symm.lt_iff_lt.mp (show i.toOrd.val < δ.toOrd.val by rw [e]; exact h)⟩,e⟩

theorem trial_exists {C : LadderTable} (h : LadderAt C δ.toOrd.val)
    {e : ℕ → Iio δ} (s : Enumerates e) (n : ℕ) : ∃ k, trial e C n k := by
  obtain ⟨i,u⟩ := ordinal_below (h.2.1 n)
  obtain ⟨j,rfl⟩ := s i
  have l : (e n).val.toOrd.val < δ.toOrd.val := ToType.mk.symm.strictMono (e n).property
  obtain ⟨m,hm⟩ := h.2.2 _ l
  obtain ⟨i,w⟩ := ordinal_below (h.2.1 m)
  obtain ⟨k,rfl⟩ := s i
  exact ⟨max j m,⟨j,le_max_left _ _,u.symm⟩,m,le_max_right _ _,k,
    ToType.mk.symm.le_iff_le.mp (show (e n).val.toOrd.val ≤ (e k).val.toOrd.val by rw [w]; exact hm),
    w.symm⟩

theorem trial_mono (e : ℕ → Iio δ) (C : LadderTable) (n : ℕ) {k l : ℕ}
    (h : k ≤ l) : trial e C n k → trial e C n l := by
  rintro ⟨⟨j,hj,p⟩,m,hm,q⟩
  exact ⟨⟨j,hj.trans h,p⟩,m,hm.trans h,q⟩

structure Plan (δ : I) where
  e : ℕ → Iio δ
  onto : Enumerates e
  budget : ℕ → ℕ → ℕ
  growing : Monotone budget

def Plan.allows (P : Plan δ) (t : ℕ) (C : LadderTable) :=
  LadderAt C δ.toOrd.val ∧ ∀ n, trial P.e C n (P.budget t n)

theorem Plan.increasing (P : Plan δ) {t u : ℕ} (h : t ≤ u) {C : LadderTable}
    (p : P.allows t C) : P.allows u C :=
  ⟨p.1,fun n => trial_mono _ _ _ (P.growing h n) (p.2 n)⟩

theorem Plan.row (P : Plan δ) {ι : Type} {D : ι → LadderTable} {t : ℕ}
    (h : ∀ i, P.allows t (D i)) : Row D δ.toOrd.val := by
  refine ⟨fun i => (h i).1,?_,?_⟩
  · intro n
    apply ((finite_lt_nat (P.budget t n + 1)).image (fun j => (P.e j).val.toOrd.val)).subset
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,l,p⟩ := ((h i).2 n).1
    exact ⟨j,Nat.lt_succ_of_le l,p.symm⟩
  · intro ξ l
    obtain ⟨a,rfl⟩ := ordinal_below l
    obtain ⟨n,rfl⟩ := P.onto a
    refine ⟨P.budget t n,fun i => ?_⟩
    obtain ⟨m,p,j,q,v⟩ := ((h i).2 n).2
    apply le_trans _ ((h i).1.1.monotone p)
    rw [v]
    exact ToType.mk.symm.monotone q

variable [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (C : Ω → LadderTable)

theorem capture (l : AtLimit δ)
    (h : ∀ᵐ x ∂μ, LadderAt (C x) δ.toOrd.val)
    (u : ∀ n, ∀ i : I, MeasurableSet {x | C x δ.toOrd.val n = i.toOrd.val}) :
    ∃ P : Plan δ, ∀ᵐ x ∂μ, ∃ t, P.allows t (C x) := by
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  obtain ⟨i,hi⟩ := (Check.limit_iff.mpr l).1
  have : Nonempty (Iio δ) := ⟨i,hi⟩
  obtain ⟨e,s⟩ := exists_surjective_nat (Iio δ)
  let V := fun n k => {x | trial e (C x) n k}
  have meas (n k) : MeasurableSet (V n k) := by
    have z : V n k = (⋃ j ≤ k, {x | C x δ.toOrd.val n = (e j).val.toOrd.val}) ∩
        (⋃ m ≤ k, ⋃ j, ⋃ (_ : (e n).val ≤ (e j).val), {x | C x δ.toOrd.val m = (e j).val.toOrd.val}) := by
      ext; simp [V,trial]
    rw [z]
    exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => u n _).inter
      (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => u m _)
  have cover (n : ℕ) : ∀ᵐ x ∂μ, ∃ k, x ∈ V n k := h.mono fun _ hx => trial_exists hx s n
  obtain ⟨b,g,p⟩ := Probability.tight μ V meas (fun n _ _ hk x => trial_mono e (C x) n hk) cover
  refine ⟨⟨e,s,b,g⟩,?_⟩
  filter_upwards [h,p] with x hx hp
  obtain ⟨t,q⟩ := hp
  exact ⟨t,hx,q⟩
end
end Neutral.Compact
