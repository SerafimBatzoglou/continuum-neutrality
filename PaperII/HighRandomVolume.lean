import PaperII.HighRandomHeader

/-! # Volume and approximation in the ground coin algebra -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}

def vol (v : Random.Event X) := (Random.weight v).toReal

theorem wt (a : Random.Event X) : Random.weight a ≠ ⊤ := measure_ne_top _ _

theorem vol_eq {A} (h : Random.Represents a A) : vol a = (Random.cube X).real A := by
  rw [vol,Random.weight_eq h,measureReal_def]

theorem vol_le : vol a ≤ vol b ↔ Random.weight a ≤ Random.weight b :=
  ENNReal.toReal_le_toReal (wt a) (wt b)

theorem vol_mono : Monotone (vol (X := X)) := fun _ _ h => vol_le.mpr (Random.weight_mono h)

theorem vol_nonneg (a : Random.Event X) : 0 ≤ vol a := ENNReal.toReal_nonneg

theorem vol_one (a : Random.Event X) : vol a ≤ 1 := by
  refine (vol_mono le_top).trans ?_
  rw [vol_eq (Random.Represents.top _),measureReal_def,measure_univ,ENNReal.toReal_one]

@[simp] theorem vol_bot : vol (⊥ : Random.Event X) = 0 := by
  rw [vol_eq (Random.Represents.bot _),measureReal_empty]

theorem vol_pos : 0 < vol a ↔ a ≠ ⊥ := by
  have h : a ≤ ⊥ ↔ vol a ≤ 0 := by rw [Random.compare,inf_bot_eq,← vol_le,vol_bot]
  rw [le_bot_iff] at h
  exact lt_iff_not_ge.trans (not_congr h.symm)

theorem vol_diff (a b : Random.Event X) : vol (a \ b) + vol (a ⊓ b) = vol a := by
  obtain ⟨A,r⟩ := Random.realize a
  obtain ⟨B,s⟩ := Random.realize b
  rw [_root_.sdiff_eq,vol_eq (r.inf s.compl),vol_eq (r.inf s),vol_eq r,← Set.sdiff_eq]
  exact measureReal_sdiff_add_inter s.1

theorem vol_sup (a b : Random.Event X) : vol (a ⊔ b) = vol a + vol (b \ a) := by
  have h := vol_diff (a ⊔ b) a
  rw [sup_sdiff,_root_.sdiff_self,bot_sup_eq,inf_eq_right.mpr le_sup_left] at h
  exact h.symm.trans (add_comm ..)

theorem vol_union (a b : Random.Event X) : vol (a ⊔ b) ≤ vol a + vol b :=
  (vol_sup a b).trans_le (add_le_add_right (vol_mono sdiff_le) _)

theorem vol_sub (h : a ≤ b) : vol (a ⊓ bᶜ) = 0 := by
  rw [← _root_.sdiff_eq,sdiff_eq_bot_iff.mpr h,vol_bot]

theorem vol_iff : vol (a \ b) = 0 ↔ a ≤ b := by
  rw [← sdiff_eq_bot_iff]
  have e : a \ b = ⊥ ↔ ¬ a \ b ≠ ⊥ := not_not.symm
  rw [e,← vol_pos,not_lt]
  exact ⟨fun h => h.le,fun h => h.antisymm (vol_nonneg _)⟩

theorem vol_bound (a b : Random.Event X) : vol a ≤ vol b + vol (a \ b) :=
  (vol_mono le_sup_right).trans_eq (vol_sup b a)

theorem vol_finite {I : Type} (f : I → Random.Event X) :
    vol (⨆ i, f i) = ⨆ s : Finset I, vol (⨆ i : s, f i.val) := by
  rw [vol,Random.finiteBound_eq,Random.finiteBound,ENNReal.toReal_iSup fun _ => wt _]
  rfl

theorem vol_triangle (a b c : Random.Event X) :
    vol (a \ c) ≤ vol (a \ b) + vol (b \ c) := by
  apply le_trans _ (vol_union ..)
  refine vol_mono (a := a \ c) (b := (a \ b) ⊔ (b \ c)) ?_
  rw [sdiff_le_iff',sup_assoc,sdiff_sup_self,←sup_assoc,sdiff_sup_self]
  exact le_sup_left.trans le_sup_left

def Near (ε : ℝ) (a b : Random.Event X) := vol (a \ b) < ε ∧ vol (b \ a) < ε

namespace Near
theorem refl (h : 0 < ε) (a : Random.Event X) : Near ε a a := by simpa [Near]
theorem symm (h : Near ε a b) : Near ε b a := ⟨h.2,h.1⟩

theorem trans (h : Near ε a b) (k : Near δ b c) : Near (ε+δ) a c := by
  refine ⟨(vol_triangle _ b _).trans_lt (add_lt_add h.1 k.1),?_⟩
  rw [add_comm]
  exact (vol_triangle _ b _).trans_lt (add_lt_add k.2 h.2)

theorem compl (h : Near ε a b) : Near ε aᶜ bᶜ := by
  simpa [Near,_root_.sdiff_eq,inf_comm] using h.symm

theorem sup (h : Near ε a b) (k : Near δ c d) : Near (ε+δ) (a ⊔ c) (b ⊔ d) := by
  have sub (a b c d : Random.Event X) : (a ⊔ c) \ (b ⊔ d) ≤ (a \ b) ⊔ (c \ d) := by
    rw [sup_sdiff]
    exact sup_le_sup (sdiff_le_sdiff_left le_sup_left) (sdiff_le_sdiff_left le_sup_right)
  exact ⟨(vol_mono (sub _ _ _ _)).trans_lt ((vol_union ..).trans_lt (add_lt_add h.1 k.1)),
    (vol_mono (sub _ _ _ _)).trans_lt ((vol_union ..).trans_lt (add_lt_add h.2 k.2))⟩
end Near

end
end PaperII.HighRandom
