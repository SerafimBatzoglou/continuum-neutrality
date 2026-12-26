import Neutral.DSupply
import Neutral.BSpecial

/-! The random order satisfies the literal D claim. For literal P
the only extra logical premise is the forcing interpretation of the
published tree theorem, in the precise form recorded below. -/
namespace Neutral.Random
open Moore Moore.Iteration Ordinal Cardinal Continuum
open Continuum.Value (some_at)
open Logic
open scoped Flypitch bSet
noncomputable section
variable {τ : Cardinal.{0}} {P : Type} [Preorder P]

theorem second (cc : CCC P) : SecondUncountable P (ℵ_ 2) := by
  have s : Order.succ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 := by simpa only [one_add_one_eq_two] using succ_aleph (1 : Ordinal.{0})
  have hi : ℵ₁ < (ℵ_ 2 : Cardinal.{0}) := (Order.lt_succ _).trans_eq s
  have rg : (ℵ_ 2 : Cardinal.{0}).IsRegular := s ▸ isRegular_succ aleph0_lt_aleph_one.le
  have c := ChainCondition.ccc_iff.mpr cc
  have a := reg_of_cc isRegular_aleph_one aleph0_lt_aleph_one le_rfl c
  have b := reg_of_cc rg (aleph0_lt_aleph_one.trans hi) hi.le c
  refine ⟨hi,preserved_of_regular a,a,preserved_of_regular b,b,?_⟩
  intro β pos lt
  have : Nonempty β.ToType := ⟨ToType.mk ⟨0,pos⟩⟩
  have low : #β.ToType ≤ #(Index ℵ₁) := by
    rw [mk_toType,show #(Index ℵ₁) = ℵ₁ from mk_ord_toType _,← Order.lt_succ_iff,s]
    exact lt_ord.mp lt
  have id : Surjects P β.ToType β.ToType := by
    refine ⟨fun i j => Value.const P (i = j),fun _ => ⟨?_,?_,?_⟩⟩
    · exact fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,i,rfl⟩
    · exact fun _ _ _ h k => Eq.trans (Eq.symm h) k
    · exact fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,i,rfl⟩
  exact id.reindex low

theorem outcome (i : ℵ₀ ≤ τ) (h : τ ^ ℵ₀ ≤ τ) : Outcome (OrderP τ) (ℵ_ 2) τ := by
  have cc := Condition.ccc (prob τ)
  have c := ChainCondition.ccc_iff.mpr cc
  have s := second cc
  obtain ⟨e⟩ : Nonempty (ℕ ↪ Index ℵ₀) :=
    (le_def _ _).mp (Cardinal.mk_nat.le.trans_eq (mk_ord_toType _).symm)
  refine ⟨(bound i h).1,fun f => c.many f (s.larger.le.trans (mk_ord_toType _).ge),s,
    fun _ k => preserved_above isRegular_aleph_one aleph0_lt_aleph_one c (s.larger.le.trans k),
    Preparation.Enumerates.nice (bound i h).2,fun i => Function.extend e (reals i) (fun _ => ⊥),?_⟩
  intro p i j n
  obtain ⟨q,l,t,a,b⟩ := distinct i j n p
  refine ⟨q,l,e t,?_⟩
  simp only [e.injective.extend_apply]
  exact ⟨a,b⟩

theorem literalD (pfa : PhiTree.PFA) (i : ℵ₀ ≤ τ) (h : τ ^ ℵ₀ ≤ τ) :
    Boolean.Forces (OrderP τ) Dependency.dClaim :=
  DBool.closed (outcome i h) (DBool.supply pfa (second (Condition.ccc (prob τ))).firstRegular)

/-- The premise `trees` is external. Its intended justification is the
published B-special theorem at ℕ × Index τ followed, inside the extension,
by `AllBSpecial.literal` and the forcing theorem. -/
theorem literalP (pfa : PhiTree.PFA) (lt : ℵ_ 2 < τ) (r : Target.OmegaList Unit τ)
    (trees : Boolean.Forces (OrderP τ) phi) (a : Claim) :
    let P := OrderP τ
    Outcome P (ℵ_ 2) τ ∧ Preparation.Uncollapsed P ∧
      (∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → Target.CofIn P ρ ρ.ord.cof) ∧
      PhiTree.Boolean.continuumEq P τ = ⊤ ∧ Boolean.Forces P (first a) ∧
      Fol.boolean_realize_sentence (_root_.V (Value P)) (SmallName.Internal.atMost 2) = ⊥ := by
  have i := (aleph0_le_aleph _).trans lt.le
  have h := Target.unit_power r
  obtain ⟨k,c,e,_,b⟩ := Target.random_result pfa lt r
  exact ⟨outcome i h,k,c,e,Boolean.first_large (outcome i h) trees
    (literalD pfa i h),b⟩
end
end Neutral.Random
