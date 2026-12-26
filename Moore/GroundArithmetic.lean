import Moore.GroundPrepared

/-!
# Counting names for functions with large range

A graph on a domain of size less than θ may have λ many possible
columns, but only a small antichain of decisions is needed for each
argument. This yields the upper bound for λ raised to every exponent
below θ through the preparatory forcing.
-/

namespace Moore.Iteration.Ground

open Cardinal Set Continuum
open Continuum.Iteration.ListName (prod)
open scoped Classical
noncomputable section

variable {θ κ : K} {P I X : Type} [Preorder P]

def column (s : Set (P × X)) (x : X) : Value P :=
  readSet {p | (p,x) ∈ s}

/-- A single row. The cut at p allows the functionality hypothesis to
be local. -/
theorem small_column (cc : ChainCondition θ P) (f : X → Value P) (p : P)
    (one : ∀ q ≤ p, ∀ x y, (f x).atCond q → (f y).atCond q → x = y) :
    ∃ s : {s : Set (P × X) // #s < θ}, ∀ x, ∀ q ≤ p,
      (column s.val x).atCond q ↔ (f x).atCond q := by
  obtain ⟨t,sub,anti,maximal⟩ := Continuum.antichain {q | q ≤ p ∧ ∃ x, (f x).atCond q}
  choose val holds using fun q : t => (sub q.property).2
  let code : t → P × X := fun q => (q.val,val q)
  refine ⟨⟨range code,mk_range_le.trans_lt (antichain_small cc anti)⟩,?_⟩
  intro x q le
  constructor
  · intro h
    apply (f x).regular
    intro r hr
    obtain ⟨u,lu,v,hv,uv⟩ := h r hr
    obtain ⟨j,e⟩ := show (v,x) ∈ range code from hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨u,lu,Value.down _ uv (holds j)⟩
  intro hx r hr
  obtain ⟨u,hu,v,vr,vu⟩ := maximal r ⟨hr.trans le,x,Value.down _ hr hx⟩
  let j : t := ⟨u,hu⟩
  have eq := one v (vr.trans (hr.trans le)) _ _ (Value.down _ vu (holds j))
    (Value.down _ (vr.trans hr) hx)
  exact ⟨v,vr,u,⟨j,Prod.ext rfl eq⟩,vu⟩

def FunctionList (P : Type) [Preorder P] (θ κ : K) : Prop :=
  ∀ ρ < θ, ∃ Z : Type, #Z ≤ κ ∧ ∃ read : Z → Index ρ → Index κ → Value P,
    ∀ (f : Index ρ → Index κ → Value P) (p : P),
      (∀ q ≤ p, ∀ i x y, (f i x).atCond q → (f i y).atCond q → x = y) →
      ∃ z, ∀ i x, ∀ q ≤ p, (read z i x).atCond q ↔ (f i x).atCond q

theorem function_list (high : ℵ₀ ≤ θ) (le : θ ≤ κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ)
    (size : #P ≤ κ) (cc : ChainCondition θ P) : FunctionList P θ κ := by
  intro ρ lt
  let row := {s : Set (P × Index κ) // #s < θ}
  let Z := Index ρ → row
  have inf := high.trans le
  have bound : #row ≤ κ := bounded_sets inf le pow (prod inf size (mk_ord_toType κ).le)
  have sz : #Z ≤ κ := by
    rw [show Z = (Index ρ → row) from rfl,mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right bound).trans (pow ρ lt)
  refine ⟨Z,sz,fun z i => column (z i).val,?_⟩
  intro f p one
  choose z hz using fun i => small_column cc (f i) p (fun q h => one q h i)
  exact ⟨z,hz⟩

theorem prepare_arithmetic (h : θ.IsInaccessible) (le : θ < κ)
    (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) (cl : ShortClosed ℵ₁ P)
    (cc : ChainCondition (ℵ_ 2) P) (size : #P ≤ κ) :
    Retained P θ ∧ FunctionList P θ κ := by
  have high : ℵ_ 2 ≤ θ := by
    rw [← succ_mu]
    exact Order.succ_le_of_lt (Prepared.of_inaccessible h).large
  exact ⟨inaccessible_retained h cl cc,
    function_list h.aleph0_lt.le le.le pow size
      (fun p => cc.many p (high.trans_eq (mk_ord_toType _).symm))⟩

end
end Moore.Iteration.Ground
