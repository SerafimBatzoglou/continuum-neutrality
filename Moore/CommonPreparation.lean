import Moore.CommonPower
import Moore.CommonDiamond

/-!
# Joint arithmetic for the two alternative preparations

The first preparatory order is a parameter satisfying a size and a
chain condition. No forcing axiom is used in this calculation. The
second preparatory order is the concrete countable-function order.
-/

namespace Moore.Common
open Cardinal Continuum StationaryName SmallName
open Moore.Iteration (reg_of_cc preserved_above)
open Moore.Iteration.Ground (K FunctionList function_list)
open Moore.Iteration.Ground.Add (Poset Result)
noncomputable section

variable {θ κ : K} {P : Type} [Preorder P]

/-- The three graph-name conclusions required for arithmetic. -/
structure Bounds (P : Type) [Preorder P] (θ κ : K) : Prop where
  preserved : ∀ ρ ≥ θ, Preparation.Preserved P ρ
  regular : ∀ ρ ≥ θ, ρ.IsRegular → RegularIn ρ P
  names : FunctionList P θ κ

/-- Internal comparisons with the set of functions on ω₁, and with the
union of the function spaces of all lengths below θ. -/
structure Values (P : Type) [Preorder P] [Nonempty P] (θ κ : K) : Prop where
  mu : sameSize (bSet.functions (SmallName.ground P (ℵ₁ : K).ord)
    (SmallName.ground P κ.ord)) (SmallName.ground P κ.ord) = ⊤
  all : sameSize (short P θ κ) (SmallName.ground P κ.ord) = ⊤

/-- The second preparation gives both kinds of arithmetic, as well as
the graph-name and internal statements of diamond and of the path count. -/
structure Second (θ κ : K) : Prop where
  result : Result θ κ
  bounds : Bounds (Poset κ) θ κ
  internal : letI := result.inhabited
             Values (Poset κ) θ κ ∧ powerSetSize (Poset κ) ℵ₀ ℵ₁ = ⊤ ∧
               powerSetSize (Poset κ) ℵ₁ κ = ⊤ ∧ diamondValue (Poset κ) = ⊤

namespace Input
variable (h : Input θ κ)
include h

theorem bounds (size : #P ≤ κ) (cc : ChainCondition θ P) : Bounds P θ κ :=
  ⟨fun _ le => preserved_above h.large.isRegular h.large.aleph0_lt cc le,
    fun _ le reg => reg_of_cc reg (h.large.aleph0_lt.trans_le le) le cc,
    function_list h.large.aleph0_lt.le h.lt.le h.powers size cc⟩

theorem values [Nonempty P] (b : Bounds P θ κ) : Values P θ κ :=
  ⟨length_value b.names _ (ord_strictMono h.mu_lt)
      (isRegular_aleph_one.ord_pos.ne'),
    short_value h.large.aleph0_lt.le h.lt.le b.names⟩

theorem second : Second θ κ := by
  have r := h.prepare
  let _ := r.inhabited
  have cc : ChainCondition θ (Poset κ) :=
    fun f => r.chain.many f (h.two_lt.le.trans_eq (mk_ord_toType _).symm)
  have b := h.bounds r.size cc
  exact ⟨r,b,h.values b,ch_value r.ch,paths_value r.upper r.lower,diamond_value r.diamond⟩

end Input

/-- The ground preparation arithmetic applies to any eligible first
order and to the constructed second order, at the same prescribed κ. -/
theorem joint (sc : Large.Supercompact θ) (gch : Preparation.GCH)
    (lt : θ < κ) (reg : κ.IsRegular) :
    θ ^< θ = θ ∧ κ ^< θ = κ ∧ ℵ_ 2 < θ ∧
    (∀ (P : Type) [Preorder P] [Nonempty P], #P ≤ κ → ChainCondition θ P →
      Bounds P θ κ ∧ RegularIn κ P ∧ Values P θ κ) ∧
    Second θ κ ∧ RegularIn κ (Poset κ) := by
  have h := prescribed sc gch lt reg
  have s := h.second
  refine ⟨inaccessible_power h.large,h.power,h.two_lt,?_,s,s.bounds.regular _ lt.le reg⟩
  intro P _ _ size cc
  have b := h.bounds size cc
  exact ⟨b,b.regular _ lt.le reg,h.values b⟩

/-- The target need not be fixed in advance. Under CH the set of
regular targets for the same calculations is unbounded. -/
theorem joint_unbounded (sc : Large.Supercompact θ) (c : (2 ^ ℵ₀ : K) = ℵ₁) (β : K) :
    ∃ κ > β, Input θ κ ∧
      (∀ (P : Type) [Preorder P] [Nonempty P], #P ≤ κ → ChainCondition θ P →
        Bounds P θ κ ∧ Values P θ κ) ∧ Second θ κ := by
  obtain ⟨κ,b,h⟩ := unbounded sc c β
  refine ⟨κ,b,h,?_,h.second⟩
  intro P _ _ size cc
  have l := h.bounds size cc
  exact ⟨l,h.values l⟩

end
end Moore.Common
