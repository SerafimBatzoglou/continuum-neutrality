import Neutral.Powers
import Neutral.LocalResult
import Neutral.Arithmetic

/-! For singular κ use the same countable-function order as in Moore.
Only a lower bound on the number of paths is forced. The proof of that
bound is the lower half of Moore.Common.paths_value. -/
namespace Neutral.Target
open Cardinal Set Continuum Value SmallName SmallName.Internal Preparation.Batch
open scoped Flypitch bSet Classical
open Moore Moore.Iteration Moore.Iteration.Ground
noncomputable section

variable {θ κ : Cardinal.{0}} {P : Type} [Preorder P]

theorem paths [Nonempty P] (low : Ground.Add.Separate P κ) :
    Internal.compare (ground P κ.ord) (bSet.bv_powerset (ground P (ℵ₁ : K).ord)) = ⊤ := by
  obtain ⟨F,apart⟩ := low
  let A := Coordinates.ord P (ℵ₁ : K).ord
  let B (i : Index κ) := A.write (F i)
  have mem (i a) : (A.point a ∈ᴮ B i) = F i a := by
    change A.trace (A.write (F i)) a = _
    rw [A.trace_write]
  rw [slots,slots]
  apply compare_lower _ _ B (fun i => A.power (F i))
  intro i j p h
  by_contra ne
  obtain ⟨q,l,n,u,v⟩ := apart p i j ne
  rw [← mem i n] at u
  rw [← mem j n] at v
  exact v q le_rfl (mem_subst (eq_refl _ _) (Value.down _ l h) u)

structure Ready (P : Type) [Preorder P] (θ κ : K) : Prop where
  retained : Retained P θ
  power : OmegaList P κ
  paths : Ground.Add.Separate P κ
  diamond : Ground.Add.Diamond P

theorem prepare (h : θ.IsInaccessible) (ch : (2 ^ ℵ₀ : K) = ℵ₁)
    (lt : θ < κ) (pow : κ ^ ℵ₀ ≤ κ) :
    let P := Ground.Add.Poset κ
    ∃ _ : Nonempty P, #P ≤ κ ∧ ShortClosed ℵ₁ P ∧ ChainCondition (ℵ_ 2) P ∧
      Ready P θ κ ∧
      Common.sameSize (bSet.functions (ground P (ℵ₀ : K).ord) (ground P κ.ord))
        (ground P κ.ord) = ⊤ ∧
      Internal.compare (ground P κ.ord) (bSet.bv_powerset (ground P (ℵ₁ : K).ord)) = ⊤ ∧
      Common.diamondValue P = ⊤ ∧ Common.powerSetSize P ℵ₀ ℵ₁ = ⊤ := by
  let P := Ground.Add.Poset κ
  let ne : Nonempty P := ⟨A.make ∅ countable_empty (fun _ => Classical.choice mu_nonempty)⟩
  have small := Ground.Add.size ((Prepared.of_inaccessible h).large.trans lt).le pow
  have cc : ChainCondition (ℵ_ 2) P := Ground.Add.chain ch
  have cl : ShortClosed ℵ₁ P := A.shortClosed
  have inf := h.aleph0_lt.le.trans lt.le
  obtain ⟨x⟩ := Index.nonempty inf
  have l := omegaList (closed_traces cl) inf pow small
  have sep := Ground.Add.separate κ
  have d : Ground.Add.Diamond P := Ground.Add.diamond x ch
  exact ⟨ne,small,cl,cc,⟨inaccessible_retained h cl cc,l,sep,d⟩,
    power_value l,paths sep,Common.diamond_value d,Common.ch_value (Ground.Add.ch_in ch)⟩

theorem prepared (lt : θ < κ) (r : Ready Unit θ κ) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Local.Achieves P θ κ :=
  Local.result (Common.prepared_unit r.retained) lt (unit_power r.power)
    (Common.diamond_unit.mp r.diamond) (Common.separate_unit r.paths)

theorem common_power (g : Preparation.GCH) (cf : ℵ₀ < κ.ord.cof) : κ ^ ℵ₀ ≤ κ :=
  (gch (Common.gch_between g le_rfl) cf).le

theorem first_power [Nonempty P] (pr : PhiTree.Proper P) (sz : #P ≤ θ) (lt : θ < κ)
    (hi : ℵ₀ ≤ θ) (pow : κ ^ ℵ₀ ≤ κ) :
    OmegaList P κ ∧ Common.sameSize (bSet.functions (ground P (ℵ₀ : K).ord)
      (ground P κ.ord)) (ground P κ.ord) = ⊤ :=
  let l := omegaList (Local.of_proper pr) (hi.trans lt.le) pow (sz.trans lt.le)
  ⟨l,power_value l⟩

end
end Neutral.Target
