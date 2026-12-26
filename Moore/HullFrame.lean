import Moore.IterationCollapse

/-!
# Ground projection and ordinal bounds

The height and the other three bounds can be computed as the least
strict upper bounds of represented ordinals below the respective cuts.
For the nodes used at successors, all four intersections have no last
point. On such sets these are the ordinary suprema.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B]
variable {F : Language A L W B}
abbrev μ : Cardinal.{0} := ℵ₁

def rank (f : Frame A) (c : Cardinal.{0}) (x : Set A) : O :=
  sSup (Order.succ '' {a : O | a < c.ord ∧ f.obj a ∈ x})

theorem lt_rank {f : Frame A} {c : Cardinal.{0}} {x : Set A} {a : O} :
    a < rank f c x ↔ ∃ b < c.ord, f.obj b ∈ x ∧ a ≤ b := by
  constructor
  · intro h
    by_contra! no
    apply h.not_ge
    apply csSup_le'
    rintro _ ⟨b,⟨hb,mb⟩,rfl⟩
    exact Order.succ_le_of_lt (no b hb mb)
  rintro ⟨b,hb,mb,le⟩
  have h : BddAbove (Order.succ '' {a : O | a < c.ord ∧ f.obj a ∈ x}) := by
    refine ⟨c.ord,?_⟩
    rintro _ ⟨d,⟨hd,_⟩,rfl⟩
    exact Order.succ_le_of_lt hd
  exact (le.trans_lt (Order.lt_succ b)).trans_le (le_csSup h ⟨b,⟨hb,mb⟩,rfl⟩)

theorem rank_lt (f : Frame A) {c : Cardinal.{0}} (reg : c.IsRegular) (uc : ℵ₀ < c)
    {x : Set A} (cnt : x.Countable) : rank f c x < c.ord := by
  let map := fun a : c.ord.ToType => f.obj a.toOrd.val
  have inj : Function.Injective map :=
    f.ord_inj.comp (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective)
  have nco : ¬ IsCofinal (map ⁻¹' x) := by
    intro h
    have le := (Order.cof_le h).trans (mk_le_aleph0_iff.mpr (cnt.preimage inj).to_subtype)
    rw [Ordinal.cof_toType,reg.cof_ord] at le
    exact uc.not_ge le
  obtain ⟨a,ha⟩ := not_isCofinal_iff.mp nco
  by_contra! h
  obtain ⟨b,hb,mb,le⟩ := lt_rank.mp (a.toOrd.property.trans_le h)
  have lt : Ordinal.ToType.mk ⟨b,hb⟩ < a := ha _ (by simp [map,Ordinal.ToType.toOrd,mb])
  have l := Ordinal.ToType.mk.symm.strictMono lt
  rw [OrderIso.symm_apply_apply] at l
  exact le.not_gt l

theorem countable_initial {b : O} (hb : b < μ.ord) : (Iio b).Countable := by
  rw [← countable_coe_iff,← mk_le_aleph0_iff,Ordinal.cardinalMk_Iio]
  simpa using Cardinal.lift_le.mpr (lt_aleph_one_iff.mp (lt_ord.mp hb))

/-- Membership of the cut itself and no greatest element below it. -/
def AtCut (f : Frame A) (c : Cardinal.{0}) (x : Set A) : Prop :=
  f.obj c.ord ∈ x ∧ f.obj 0 ∈ x ∧
    ∀ a < c.ord, f.obj a ∈ x → ∃ b < c.ord, f.obj b ∈ x ∧ a < b

/-- The literal ground requirements on a level. At a limit the height
must be an initial segment of ω₁, but no knowledge of the cut level
in the elementary set is required. -/
structure Node (f : Frame A) (cut : O → Fin 3 → Cardinal.{0}) (k : O) (x : Set A) : Prop where
  small : x.Countable
  level : x ⊆ f.H k
  active : f.active x k
  limit : Order.IsSuccLimit (f.height x)
  count : f.height x < μ.ord
  initial : ∀ a < μ.ord, f.obj a ∈ x ↔ a < f.height x
  atSucc : ∀ j, k = Order.succ j → AtCut f μ x ∧ ∀ i, AtCut f (cut k i) x

abbrev Small (A : Type u) := {x : Set A // x.Countable}

/-- Conditions on the ambient representation. At unused levels
(in particular level zero) one can take all three cuts equal to μ.
Only countable sets require injective names. -/
structure Geometry (F : Language A L W B) where
  coding : Function.Injective (fun x : Small A => F.name x.val)
  cut : O → Fin 3 → Cardinal.{0}
  reg : ∀ k i, (cut k i).IsRegular
  large : ∀ k i, ℵ₀ < cut k i
  ambient : ∀ k i, ∀ a ≤ (cut k i).ord, F.obj a ∈ F.H k
  height : ∀ x : Set A, x.Countable → F.height x = rank F.toFrame μ x
  bound : ∀ k i (x : Set A), x.Countable → F.bound k i x = rank F.toFrame (cut k i) x
  legal : ∀ k x, Node F.toFrame cut k x → F.shape k x
  small : ∀ k x, F.shape k x → x.Countable

namespace Geometry

variable (G : Geometry F)
include G

theorem height_small {x : Set A} (h : x.Countable) : F.height x < μ.ord := by
  rw [G.height x h]
  exact rank_lt F.toFrame isRegular_aleph_one aleph0_lt_aleph_one h

theorem heights (α : O) : CountableHeights F α :=
  fun k _ x h => G.height_small (G.small k x h)

theorem ambient_mu (k : O) (a : O) (h : a ≤ μ.ord) : F.obj a ∈ F.H k :=
  G.ambient k 0 a (h.trans (ord_le_ord.mpr (aleph_one_le_iff.mpr (G.large k 0))))

end Geometry

end
end Moore.Iteration.Skolem

