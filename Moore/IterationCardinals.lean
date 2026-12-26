import Moore.IterationNames
import Continuum.RelativeClubs

/-!
# Cardinal preservation for the trace iteration

Preservation and regularity refer to Boolean graphs on a small preorder,
using the definitions in the earlier Continuum development. We use the
chain condition at and above θ. Below θ the fixed cuts remain regular
up to the stage at which they are used. The argument for ω₁ instead
uses the product master with the trivial factor.
-/

namespace Moore.Iteration
open Moore.Traces Set Cardinal
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ τ : Cardinal.{0}} {α β : O}

open Continuum.StationaryName (RegularIn regular_in closure_of_chain)
open Continuum.Preparation (Preserved Enumerates)
open Continuum.Value (some_at)
variable {F : Language A L W B} {P : Type} [Preorder P] {κ : Cardinal.{0}}

/-- Regularity of every regular uncountable cardinal at or above the
chain bound. In particular this applies while choosing the cuts. -/
theorem reg_of_cc (rg : κ.IsRegular) (inf : ℵ₀ < κ)
    (le : θ ≤ κ) (cc : Continuum.ChainCondition θ P) : RegularIn κ P := by
  have reg : Continuum.RegularHeight κ := ⟨rg,inf⟩
  exact regular_in reg (closure_of_chain reg (fun p => cc.many p ((mk_ord_toType _).ge.trans' le)))

theorem preserved_of_regular (rg : RegularIn κ P) : Preserved P κ := by
  intro α l p f total single onto
  apply rg α l p f total single
  intro j
  apply (some_at ..).mpr
  intro q le
  obtain ⟨r,hr,i,h⟩ := (some_at ..).mp (onto j) q le
  refine ⟨r,hr,i,(some_at ..).mpr ?_⟩
  intro u hu
  exact ⟨u,le_rfl,⟨j,mem_Ici.mpr le_rfl⟩,Value.down _ hu h⟩

/-- No cone has a graph surjecting from a smaller ground ordinal, even
when the target above θ is singular. -/
theorem preserved_above (reg : θ.IsRegular) (inf : ℵ₀ < θ)
    (cc : Continuum.ChainCondition θ P) (le : θ ≤ κ) : Preserved P κ := by
  rcases le.eq_or_lt with rfl|lt
  · exact preserved_of_regular (reg_of_cc reg inf le_rfl cc)
  intro α ha p f _ single onto
  let possibilities (i) := {j | ∃ q ≤ p, (f i j).atCond q}
  have small (i) : #(possibilities i) < θ := by
    choose q hq eq using fun j : possibilities i => j.property
    by_contra! h
    obtain ⟨x,y,ne,r,rx,ry⟩ := cc.many q h
    exact ne (Subtype.ext (single r (rx.trans (hq x)) _ _ _
      (Value.down _ rx (eq x)) (Value.down _ ry (eq y))))
  have large : (⋃ i, possibilities i) = Set.univ := by
    ext j
    obtain ⟨q,hq,i,h⟩ := (some_at ..).mp (onto j) p le_rfl
    exact iff_of_true (mem_iUnion.mpr ⟨i,q,hq,h⟩) (mem_univ _)
  have size := Continuum.Delta.union_bound (inf.le.trans (le_max_left θ α.card))
    ((mk_toType α).le.trans (le_max_right _ _))
    (f := possibilities) (fun i => (small i).le.trans (le_max_left _ _))
  rw [large,mk_univ,mk_ord_toType] at size
  exact (max_lt lt (lt_ord.mp ha)).not_ge size

theorem reals_enumerated (inf : ℵ₀ ≤ τ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (size : #P ≤ τ)
    (cc : Continuum.ChainCondition θ P) (lt : ℵ₀ < θ) : Enumerates P ℵ₀ τ :=
  Enumerates.of_small (names_bound inf le pow size cc ((mk_ord_toType _).trans_lt lt))
    (fun X => X) (fun X p => ⟨p,le_rfl,X,fun _ _ _ => Iff.rfl⟩)


/-- Ground data of a countable elementary set for a fixed stage.
The successor implication is a separate forcing transfer. There is no
requirement of a prefix generic living in the ground model. -/
structure ModelAt (F : Language A L W B) (α : O) (M : Set A)
    (N : Elementary F M Unit) : Prop where
  count : M.Countable
  shape : ∀ k ≤ α, F.active M k → F.shape k (F.proj M k)
  zero : F.obj 0 ∈ M
  stage : F.obj α ∈ M
  succ : ∀ i < α, F.obj i ∈ M → F.obj (Order.succ i) ∈ M
  pred : ∀ i < α, F.obj (Order.succ i) ∈ M → F.obj i ∈ M
  unit : N.knowsU ()
  step : ∀ i < α, F.obj i ∈ M → Master F N i → Master F N (Order.succ i)

/-- Countable elementary sets closed under any specified countable
list of decision predicates. The predicate family is chosen before the
elementary set. There is no density, regularity or preservation requirement
on these predicates. -/
def Rich (F : Language A L W B) (α : O) : Prop :=
  ∀ p, Good F α p → ∀ s : Set A, s.Countable →
    ∀ (J : Type), Countable J → ∀ φ : J → Plan A L → O → Prop,
      ∃ (M : Set A) (N : Elementary F M Unit), ModelAt F α M N ∧ N.knows p ∧ s ⊆ M ∧
        (∀ j, N.knowsD (fun r _ => ∃ b, φ j r b)) ∧
        (∀ j r, N.knows r → (∃ b, φ j r b) → ∃ b, F.obj b ∈ M ∧ φ j r b)

theorem ModelAt.master (hF : Persistent F) {M : Set A} {N : Elementary F M Unit}
    (h : ModelAt F α M N) : Master F N α := by
  obtain ⟨C⟩ := choose_antichains Unit
  have closed : ClosedAtZero F N C := fun _ _ _ _ _ => h.unit
  exact iterate_master F hF N C closed (fun s _ => (Set.toFinite s).countable) h.zero
    h.succ h.pred h.step α le_rfl h.stage

/-- The set of ω₁-indices whose ordinal representations belong to M
has a strict countable upper bound. -/
theorem bound_in_model (F : Language A L W B) {M : Set A} (cnt : M.Countable) :
    ∃ b : Index ℵ₁, ∀ x : Index ℵ₁, F.obj x.toOrd.val ∈ M → x < b := by
  let t := fun x : Index ℵ₁ => F.obj x.toOrd.val
  have inj : Function.Injective t :=
    F.ord_inj.comp (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective)
  have nco : ¬ IsCofinal (t ⁻¹' M) := by
    intro h
    have le := (Order.cof_le h).trans (mk_le_aleph0_iff.mpr (cnt.preimage inj).to_subtype)
    rw [Ordinal.cof_toType,isRegular_aleph_one.cof_ord] at le
    exact aleph0_lt_aleph_one.not_ge le
  exact not_isCofinal_iff.mp nco

/-- Direct Boolean-graph proof that no condition forces a shorter
sequence cofinal in ω₁. -/
theorem regular_mu (R : Presentation F α) (models : Rich F α) :
    RegularIn ℵ₁ (Cond F R) := by
  intro δ hδ p f total single cof
  let φ (j : δ.ToType) (r : Plan A L) (a : O) :=
    (a = 0 ∧ ¬ Compatible F α r p.plan) ∨
    ∃ q : Cond F R, q.plan = r ∧ q ≤ p ∧ ∃ x : Index ℵ₁, x.toOrd.val = a ∧ (f j x).atCond q
  have cnt : Countable δ.ToType :=
    mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp ((mk_toType _).trans_lt (lt_ord.mp hδ)))
  obtain ⟨M,N,m,np,_,known,witness⟩ := models p.plan p.good ∅ countable_empty _ cnt φ
  have dense (j : δ.ToType) : Dense F α (fun r (_ : Unit) => ∃ a, φ j r a) := by
    intro r hr u
    by_cases h : Compatible F α r p.plan
    · obtain ⟨v,hv,hvr,hvp⟩ := h
      obtain ⟨s,rfl⟩ := R.cover hv
      obtain ⟨q,hq,x,hx⟩ := (some_at ..).mp (total j) s hvp
      exact ⟨q.plan,u,q.good,through_trans F R.persistent hq hvr,le_rfl,
        x.toOrd.val,Or.inr ⟨q,rfl,hq.trans hvp,x,rfl,hx⟩⟩
    exact ⟨r,u,hr,through_self F _ _,le_rfl,0,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨v,hv,hvp,mv,_⟩ :=
    add_master F R.persistent N.model m.count m.shape p.good (N.unpack _ _ p.good np)
  obtain ⟨s,rfl⟩ := R.cover hv
  obtain ⟨b,hb⟩ := bound_in_model F m.count
  obtain ⟨r,hr,j,hj⟩ := (some_at ..).mp (cof b) s hvp
  obtain ⟨q,hq,x,hx⟩ := (some_at ..).mp hj r le_rfl
  have qs : q ≤ s := hq.trans hr
  have qp : q ≤ p := qs.trans hvp
  obtain ⟨t,_,nt,_,_,dt,⟨v,hv,hvq,hvt⟩,_⟩ :=
    m.master R.persistent _ q.good (contains_mono F qs mv) _ (known j) (dense j) ()
  obtain ⟨w,rfl⟩ := R.cover hv
  obtain ⟨a,ma,(⟨_,no⟩|⟨u,rfl,_,y,rfl,hy⟩)⟩ := witness j t nt dt
  · exact no ⟨w.plan,w.good,hvt,through_trans F R.persistent hvq qp⟩
  have eq := single w ((show w ≤ q from hvq).trans qp) j _ _
    (Value.down _ hvq hx) (Value.down _ hvt hy)
  exact (hb y ma).not_ge (x.property.trans_eq eq)

end
end Moore.Iteration



