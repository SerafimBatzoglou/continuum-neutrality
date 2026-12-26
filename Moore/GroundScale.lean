import Moore.HullFrame

/-!
# The scale of ambient levels and game cuts

This recursion uses only the arithmetic of the prepared ground.
In particular, θ need not still be a strong limit.
-/

namespace Moore.Iteration.Ground

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section
abbrev K := Cardinal.{0}

/-- Closure properties of the prepared θ. -/
structure Prepared (θ : K) : Prop where
  regular : θ.IsRegular
  large : ℵ₁ < θ
  limit : Order.IsSuccLimit θ
  powers : ∀ ρ < θ, ρ ^ ℵ₀ < θ

def high (ρ : K) : K := Order.succ (Order.succ (Order.succ (ρ ^ ℵ₀)))

def next (i : O) (prev : ∀ j : O, j < i → K) : K :=
  Order.succ (max (max ℵ₁ i.card)
    (⨆ j : i.ToType, high (prev j.toOrd.val j.toOrd.property)))

def τ : O → K := WellFounded.fix wellFounded_lt next

def a (i : O) := Order.succ (τ i ^ ℵ₀)
def b (i : O) := Order.succ (a i)
def c (i : O) := Order.succ (b i)

theorem unfold_τ (i : O) :
    τ i = Order.succ (max (max ℵ₁ i.card) (⨆ j : i.ToType, c j.toOrd.val)) := by
  unfold τ
  rw [WellFounded.fix_eq]
  rfl

theorem mu_lt (i : O) : ℵ₁ < τ i := by
  rw [unfold_τ]
  exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)

theorem above (i : O) : i < (τ i).ord := by
  rw [lt_ord,unfold_τ]
  exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)

theorem regular_τ (i : O) : (τ i).IsRegular := by
  rw [unfold_τ]
  exact isRegular_succ (aleph0_lt_aleph_one.le.trans
    ((le_max_left _ _).trans (le_max_left _ _)))

theorem τ_lt_a (i : O) : τ i < a i :=
  (self_le_power _ one_lt_aleph0.le).trans_lt (Order.lt_succ _)
theorem a_lt_b (i : O) : a i < b i := Order.lt_succ _
theorem b_lt_c (i : O) : b i < c i := Order.lt_succ _
theorem τ_lt_c (i : O) : τ i < c i := (τ_lt_a i).trans ((a_lt_b i).trans (b_lt_c i))

theorem c_lt_τ {j i : O} (h : j < i) : c j < τ i := by
  rw [unfold_τ]
  have le := le_ciSup (f := fun y : i.ToType => c y.toOrd.val) bddAbove_of_small
    (Ordinal.ToType.mk ⟨j,h⟩)
  simp only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] at le
  exact (le.trans (le_max_right _ _)).trans_lt (Order.lt_succ _)

theorem increasing : StrictMono τ := fun i _ h => (τ_lt_c i).trans (c_lt_τ h)

theorem increasing_a : StrictMono a := fun i j h =>
  (a_lt_b i).trans ((b_lt_c i).trans ((c_lt_τ h).trans (τ_lt_a j)))

theorem regular_a (i : O) : (a i).IsRegular :=
  isRegular_succ (((aleph0_lt_aleph_one.trans (mu_lt i)).le).trans
    (self_le_power _ one_lt_aleph0.le))

theorem regular_b (i : O) : (b i).IsRegular :=
  isRegular_succ (regular_a i).aleph0_le

theorem regular_c (i : O) : (c i).IsRegular :=
  isRegular_succ (regular_b i).aleph0_le

variable {θ : K}

theorem Prepared.τ_lt (h : Prepared θ) (i : O) (hi : i < θ.ord) : τ i < θ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [unfold_τ]
    apply h.limit.succ_lt
    refine max_lt (max_lt h.large (lt_ord.mp hi)) ?_
    apply Cardinal.iSup_lt_of_lt_cof_ord
    · rw [h.regular.cof_ord,mk_toType]
      exact lt_ord.mp hi
    intro j
    have l : j.toOrd.val < i := j.toOrd.property
    have p := h.powers _ (ih _ l (l.trans hi))
    exact h.limit.succ_lt (h.limit.succ_lt (h.limit.succ_lt p))

theorem Prepared.a_lt (h : Prepared θ) (i : O) (hi : i < θ.ord) : a i < θ :=
  h.limit.succ_lt (h.powers _ (h.τ_lt i hi))

theorem Prepared.c_lt (h : Prepared θ) (i : O) (hi : i < θ.ord) : c i < θ :=
  h.limit.succ_lt (h.limit.succ_lt (h.a_lt i hi))

end
end Moore.Iteration.Ground
