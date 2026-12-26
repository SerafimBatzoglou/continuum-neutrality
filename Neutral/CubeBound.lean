import Neutral.Coin
/-! Cardinal arithmetic of the product random order. The only bound on
the target used for counting all measurable events is τ ^ ℵ₀ ≤ τ. -/
namespace Neutral.Random
open Continuum MeasureTheory Set Cardinal Filter
open scoped Classical
noncomputable section
variable {τ : Cardinal.{0}} {J : Type}
abbrev Events (Ω : Type) [MeasurableSpace Ω] := {E : Set Ω // MeasurableSet E}

theorem order_size {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
    #(Condition μ) ≤ #(Events Ω) := by
  apply mk_le_of_injective (f := fun p : Condition μ => (⟨p.val,p.meas⟩ : Events Ω))
  rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e
  have : x = y := congrArg Subtype.val e
  subst y
  rfl

theorem value_size {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    #(B μ) ≤ #(Events Ω) := by
  choose A a using fun v : B μ => realize v
  apply mk_le_of_injective (f := fun v : B μ => (⟨A v,(a v).1⟩ : Events Ω))
  intro v w e
  exact ((a v).eq (a w)).mpr (by rw [show A v = A w from congrArg Subtype.val e])

theorem events_size (i : ℵ₀ ≤ τ) (b : #J ≤ τ) (h : τ ^ ℵ₀ ≤ τ) :
    #(Events (J → Bool)) ≤ τ := by
  let F : J × Set Bool → Set (J → Bool) := fun p => Function.eval p.1 ⁻¹' p.2
  let S := {s : Set (J → Bool) | ∃ j, ∃ t : Set Bool, MeasurableSet t ∧ Function.eval j ⁻¹' t = s}
  have size : #S ≤ τ := by
    have c : #(Set Bool) ≤ τ := (mk_le_aleph0_iff.mpr inferInstance).trans i
    have sub : S ⊆ range F := by
      rintro _ ⟨j,t,_,rfl⟩
      exact ⟨(j,t),rfl⟩
    refine (mk_le_mk_of_subset sub).trans (mk_range_le.trans ?_)
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' b c).trans (mul_eq_self i).le
  have w := MeasurableSpace.cardinal_measurableSet_le S
  rw [show MeasurableSpace.generateFrom S = (inferInstance : MeasurableSpace (J → Bool)) from
    MeasurableSpace.pi_eq_generateFrom_projections.symm] at w
  exact w.trans ((power_le_power_right
    (max_le size (le_trans (show 2 ≤ ℵ₀ by rw [← mk_bool]; exact mk_le_aleph0_iff.mpr inferInstance) i))).trans h)

abbrev Space (τ : Cardinal.{0}) := ℕ × Index τ → Bool
abbrev prob (τ : Cardinal.{0}) := cube (ℕ × Index τ)
abbrev OrderP (τ : Cardinal.{0}) := Condition (prob τ)

instance [MeasurableSpace J] (μ : Measure J) [IsProbabilityMeasure μ] : Nonempty (Condition μ) :=
  ⟨univ,MeasurableSet.univ,by simp⟩

theorem bound (i : ℵ₀ ≤ τ) (h : τ ^ ℵ₀ ≤ τ) :
    #(OrderP τ) ≤ τ ∧ #(Index ℵ₀ → B (prob τ)) ≤ τ := by
  have s : #(ℕ × Index τ) ≤ τ := by
    rw [mk_prod,lift_id,lift_id,mk_nat,mk_ord_toType]
    exact (mul_le_mul' i le_rfl).trans (mul_eq_self i).le
  have e := events_size i s h
  refine ⟨(order_size _).trans e,?_⟩
  rw [mk_arrow,mk_ord_toType,lift_id,lift_id]
  exact (power_le_power_right ((value_size (prob τ)).trans e)).trans h

def yes (j : Index τ) (n : ℕ) : Set (Space τ) := {x | x (n,j) = true}

theorem measurable (j : Index τ) (n : ℕ) : MeasurableSet (yes j n) :=
  measurable_pi_apply (X := fun _ : ℕ × Index τ => Bool) (n,j) (measurableSet_singleton true)

def reals (j : Index τ) (n : ℕ) := event (prob τ) (yes j n)

theorem distinct (i j : Index τ) (h : i ≠ j) (p : OrderP τ) :
    ∃ q ≤ p, ∃ n, (reals i n).atCond q ∧ ((reals j n)ᶜ).atCond q := by
  let E (n : ℕ) := yes i n ∩ (yes j n)ᶜ
  have e : p.val ≤ᵐ[prob τ] ⋃₀ range E := by
    filter_upwards [separate h] with x hx
    intro _
    obtain ⟨n,u,v⟩ := hx
    exact mem_sUnion.mpr ⟨E n,mem_range_self _,u,fun t =>
      Bool.false_ne_true (v.symm.trans t)⟩
  obtain ⟨_,⟨n,rfl⟩,w⟩ := p.overlap (countable_range E) e
  let q : OrderP τ := ⟨p.val ∩ E n,
    p.meas.inter ((measurable i n).inter (measurable j n).compl),w⟩
  exact ⟨q,inter_subset_left,n,((event_rep _ (measurable i n)).2 q).mpr
    (Eventually.of_forall fun _ t => t.2.1),
    ((event_rep _ (measurable j n)).compl.2 q).mpr (Eventually.of_forall fun _ t => t.2.2)⟩

open Continuum.SmallName Continuum.SmallName.Internal
open Moore.PhiTree.Boolean (continuumEq)
open scoped Flypitch bSet

theorem continuum (i : ℵ₀ ≤ τ) (h : τ ^ ℵ₀ ≤ τ) : continuumEq (OrderP τ) τ = ⊤ := by
  simp only [continuumEq,compare_upper (Continuum.Preparation.Enumerates.nice (bound i h).2),
    lower_of_reals (μ := ℵ₀) (κ := τ) le_rfl reals distinct,inf_top_eq]

open Fol (boolean_realize_sentence)

/-- Specialize the final internal comparison of Moore.PhiTree.Boolean.continuum_large
using the random reals instead of the earlier forcing result. -/
theorem continuum_large (big : ℵ_ 2 < τ) :
    boolean_realize_sentence (_root_.V (Value (OrderP τ))) (atMost 2) = ⊥ := by
  let P := OrderP τ
  let F := reals (τ := τ)
  have g := distinct (τ := τ)
  let A := Coordinates.ord P (ℵ₀ : Cardinal.{0}).ord
  obtain ⟨e⟩ : Nonempty (ℕ ↪ Index ℵ₀) :=
    (le_def _ _).mp (Cardinal.mk_nat.le.trans_eq (mk_ord_toType _).symm)
  let B (i : Index τ) := Function.extend e (F i) (fun _ => ⊥)
  let x (i : Index τ) := A.write (B i)
  have eq (i n) : (A.point (e n) ∈ᴮ x i) = F i n := by
    change A.trace (A.write (B i)) (e n) = _
    rw [A.trace_write]
    exact e.injective.extend_apply _ _ _
  apply bot_unique
  intro p h
  have yes : forcedAt p (atMost 2) := Continuum.Value.le_cone.mpr h
  have mem (i) : (x i ∈ᴮ bSet.bv_powerset bSet.omega).atCond p := by
    have a : (x i ∈ᴮ bSet.bv_powerset (ground P (ℵ₀ : Cardinal.{0}).ord)).atCond p := by
      rw [ground_eq]
      exact A.power _ p
    exact mem_subst (eq_refl _ _) (Continuum.Value.le_cone.mp
      (bSet.bv_powerset_congr (Continuum.Value.le_cone.mpr (eq_flip (omega_is_ground p))))) a
  have dis (i j) (q) (_ : q ≤ p) (u : (x i =ᴮ x j).atCond q) : i = j := by
    by_contra ne
    obtain ⟨t,l,n,a,b⟩ := g _ _ ne q
    dsimp only [F] at eq
    rw [← eq i n] at a
    rw [← eq j n] at b
    exact b t le_rfl (mem_subst (eq_refl _ _) (Value.down _ l u) a)
  have bound := atMost_bound (Condition.ccc (prob τ)) yes x mem dis
  exact big.not_ge (by simpa [Index] using bound)
end
end Neutral.Random
