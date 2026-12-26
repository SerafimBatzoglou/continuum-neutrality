import PaperII.CHFirstTransfer

/-! # Cardinal bounds for codes of semigenericity tests -/
namespace PaperII.CHFirst
open Neutral.Long Set Cardinal Continuum Moore.Reading
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {M : K → Prop} (s : Source θ M)

theorem small_bound : #Small ≤ 2 ^ ℵ₁ := by
  have u : #I = ℵ₁ := by rw [I,← ord_aleph,mk_ord_toType]
  have w : #(Fin 4) ≤ ℵ₁ :=
    (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_lt_aleph_one.le
  have h : #I ^ ℵ₀ ≤ 2 ^ ℵ₁ := by
    apply (power_le_power_right (u.le.trans (cantor _).le)).trans
    rw [← power_mul]
    exact power_le_power_left two_ne_zero
      (mul_le_of_le aleph0_lt_aleph_one.le le_rfl aleph0_lt_aleph_one.le)
  simp only [Small,mk_arrow,lift_id,mk_nat]
  apply (power_le_power_right h).trans
  rw [← power_mul]
  exact power_le_power_left two_ne_zero (mul_le_of_le aleph0_lt_aleph_one.le le_rfl w)

theorem small_lt (h : θ.IsInaccessible) : #Small < θ :=
  small_bound.trans_lt (h.isStrongLimit.2 (Moore.Iteration.Ground.Prepared.of_inaccessible h).large)

theorem room (i : Stage θ) : #Small ≤ #(Aside.Labels s i) := by
  change #Small ≤ #(Index (2 ^ (s.line i).c))
  rw [mk_ord_toType]
  exact small_bound.trans (power_le_power_left two_ne_zero
    (Moore.Iteration.Ground.Prepared.of_inaccessible (s.large _ (s.line i).mc)).large.le)

def mark (i : Stage θ) : Small ↪ Option (Aside.Labels s i) :=
  (Classical.choice ((le_def _ _).mp (room s i))).trans ⟨some,fun _ _ e => Option.some.inj e⟩

theorem many_whole (i : Stage θ) : #(L i) ≤ #(Whole L) := by
  choose f h using fun a : L i => HighPath.view_onto (L := L) (i := i)
    (Plan.blank L (Iio i),some a)
  apply mk_le_of_injective (f := f)
  intro a b k
  have e := h a
  rw [k,h b] at e
  exact Option.some.inj (Prod.mk.inj e).2.symm

theorem enough : #(Whole (Aside.Labels s) × Small) ≤ #(Whole (Aside.Labels s)) := by
  let i : Stage θ := Ordinal.ToType.mk ⟨0,ord_pos.mpr (aleph0_pos.trans s.inaccessible.aleph0_lt)⟩
  have hi := many_whole (L := Aside.Labels s) i
  have hu : ℵ₀ ≤ #(Aside.Labels s i) := by
    change ℵ₀ ≤ #(Index (2 ^ (s.line i).c))
    rw [mk_ord_toType]
    exact (s.large _ (s.line i).mc).aleph0_lt.le.trans (cantor _).le
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le (hu.trans hi) le_rfl ((room _ _).trans hi)

def fullMark : Whole (Aside.Labels s) × Small ↪ Whole (Aside.Labels s) :=
  Classical.choice ((le_def _ _).mp (enough s))


def complete : Rule (Aside.Labels s) := fun i O F =>
  Towers.Common O F (@master _ _ O (mark s i))

theorem complete_at (W : Neutral.Long.Run (Aside.Labels s)) (i : Stage θ)
    (v : Law (W.before i) (W i)) (h : complete s i (W.before i) (W i)) :
    Towers.CommonAt W i (whole (fullMark s) W) :=
  at_letter _ v (mark s i) h

end
end PaperII.CHFirst
