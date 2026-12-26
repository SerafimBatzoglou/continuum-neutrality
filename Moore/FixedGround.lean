import Moore.GroundPlatform
import Moore.ChartAlong

/-!
# Fixed legal-node charts in the prepared ground

Only the tests of the given condition contribute to the dense
requests. The platform includes every legal node independently
of the prefix family. Prefix books exist here before any assertion
of richness or preservation by the iteration.
-/
namespace Moore.Iteration.Ground
open Moore.Traces Set Cardinal Ordinal Moore.Reading
open Coding.Data (legalSet Catalogue Platform)
open Continuum (Index)
open scoped Classical
noncomputable section
variable {θ κ : K} {T : Template}
    (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Word)
    (ok : Coding.Targets T.key t)
    {i : O} {D : Coding.Data.Record κ Object}
    {R : Presentation ((data table t).base.language D) i}

include ok in
theorem legal_platform :
    Nonempty (Platform (data table t) i (legalSet (data table t) D i)) := by
  let k := Order.succ i
  have le : ℵ₀ ≤ τ k ^ ℵ₀ :=
    (aleph0_lt_aleph_one.trans (mu_lt k)).le.trans (self_le_power _ one_lt_aleph0.le)
  have pow : (τ k ^ ℵ₀) ^ ℵ₀ ≤ τ k ^ ℵ₀ := by rw [← power_mul,aleph0_mul_aleph0]
  have levels : Lists (τ k ^ ℵ₀) ((data table t).frame.H k) :=
    ⟨Codes k,(codes_size k).le,listH k,(exact_range k).ge⟩
  have sub : legalSet (data table t) D i ⊆ Lists.smallParts ((data table t).frame.H k) :=
    fun _ m => ⟨m.1,m.2.2.2.1⟩
  obtain ⟨L⟩ := Coding.reindex levels
  obtain ⟨N⟩ := Coding.reindex ((levels.countable_sets le pow).smaller sub)
  exact ⟨L,N,Coding.Data.facts (aligned table t i) ok
    (fun _ m => onLevel table t (Coding.Data.legal_shape m)),stamp_mem table t⟩

def legalPlatform (D : Coding.Data.Record κ Object) (i : O)
    (ok : Coding.Targets T.key t) : Platform (data table t) i (legalSet (data table t) D i) :=
  Classical.choice (legal_platform table t ok)

variable (C : Catalogue R)

def legalStage (ok : Coding.Targets T.key t) (C : Catalogue R) :=
  C.fixedStage (legalPlatform table t D i ok) empty

def legalChart (ok : Coding.Targets T.key t) (C : Catalogue R) :
    Chart ((data table t).base.language D) i (legalStage table t ok C) :=
  C.fixedChart (legalPlatform table t D i ok) empty

theorem legalSetup (ok : Coding.Targets T.key t) (C : Catalogue R) :
    (legalChart table t ok C).Setup R :=
  C.alignedSetup (legalPlatform table t D i ok) empty (aligned table t i)
    (fun _ m => onLevel table t (Coding.Data.legal_shape m))

theorem book_setup (ok : Coding.Targets T.key t)
    (h : Prepared θ) (lt : θ < κ) (pow : ∀ ρ < θ, κ ^ ρ ≤ κ) (hi : i < θ.ord) :
    ∃ (R : Presentation (data table t).order i) (b : Books (Cond _ R) (Index κ))
      (C : Catalogue R),
      (data table t).record (Order.succ i) =
        (data table t).signal i (data table t).record R b ∧
      C.entries = b.catalog ∧ (legalChart table t ok C).Setup R := by
  let z := bounds table t h lt pow
  obtain ⟨R,b,e⟩ := z.books hi (z.chain.1 i hi)
  let C : Catalogue R := ⟨b.catalog,congrArg Signals.named e,congrArg Signals.test e⟩
  exact ⟨R,b,C,e,rfl,legalSetup table t ok C⟩

end
end Moore.Iteration.Ground
