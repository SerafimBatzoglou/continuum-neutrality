import Moore.IterationCollapse
import Continuum.CohenReals

/-!
# The continuum in Boolean-graph form

The first block contains the independent Cohen factor. Since the earlier
prefix is trivial, refining this factor can be done at the first level.
We lift the resulting projection through all subsequent checks and prove
dense separation of the τ named subsets of the natural numbers.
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

open Continuum.Cohen (AddReals)
open Continuum.Preparation (Preserved Enumerates)
variable {F : Language A L W B}

/-- Every prefix condition has some interpretation. This only requires
nonvacuity of the local semantics. No dense sets need to be met. -/
def Nonvacuous (F : Language A L W B) (α : O) : Prop :=
  ∀ i < α, ∀ p, Good F i p → ∃ w, F.admits (Order.succ i) w p

/-- Projection of block labels at the first level. Only the order on
the individual block occurs in these hypotheses. -/
structure FirstCohen (F : Language A L W B) (τ : Cardinal.{0}) where
  bits : Option L → AddReals (Index τ)
  mono : ∀ w d e, F.allowed (Order.succ 0) w d → F.allowed (Order.succ 0) w e →
    F.block (Order.succ 0) w d ≤ F.block (Order.succ 0) w e → bits d ≤ bits e
  refine : ∀ d r, r ≤ bits d → ∃ e, bits e = r ∧
    ∀ w, F.allowed (Order.succ 0) w d → F.allowed (Order.succ 0) w e ∧
      F.block (Order.succ 0) w e ≤ F.block (Order.succ 0) w d

namespace FirstCohen
variable (C : FirstCohen F τ)

def replace (d : Entry A L) (e : Option L) : Entry A L := {d with block := e}

def change (p : Plan A L) (e : Option L) : Plan A L :=
  ⟨p.gens,fun k => if k = Order.succ 0 then replace (p.data k) e else p.data k⟩

theorem extend (hF : Persistent F) (ha : Order.succ 0 ≤ α)
    {p : Plan A L} (hp : Good F α p) (r : AddReals (Index τ))
    (le : r ≤ C.bits (p.data (Order.succ 0)).block) :
    ∃ q, Good F α q ∧ Through F α q p ∧ C.bits (q.data (Order.succ 0)).block = r := by
  obtain ⟨e,eq,he⟩ := C.refine _ r le
  let j : O := Order.succ 0
  let q := change p e
  have top : q.data j = replace (p.data j) e := ite_eq_left rfl
  have off (k) (h : k ≠ j) : q.data k = p.data k := ite_eq_right h
  have low (k) (hk : k < j) : Step F k q p := by
    unfold Step
    rw [off k hk.ne]
    exact ⟨Subset.rfl,en_self _,fun _ _ => le_rfl⟩
  have ext : Through F α q p := by
    intro k _
    by_cases h : k = j
    · subst k
      refine ⟨Subset.rfl,?_,?_⟩
      · rw [top]; exact ⟨Subset.rfl,Subset.rfl⟩
      · intro w hw
        rw [top]
        exact (he w (hp.valid j ha w (hF j q p low w hw)).1).2
    · unfold Step
      rw [off _ h]; exact ⟨Subset.rfl,en_self _,fun _ _ => le_rfl⟩
  refine ⟨q,⟨hp.gen,?_,hp.chain,?_,?_⟩,ext,?_⟩
  · obtain ⟨s,hs,empty⟩ := hp.data
    refine ⟨insert j s,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨ha,0,rfl⟩
      exact hs _ hk
    intro k hk
    simp only [Finset.mem_insert,not_or] at hk
    exact (off _ hk.1).trans (empty k hk.2)
  · intro k
    by_cases h : k = j
    · rw [h,top]; exact hp.typed j
    rw [off _ h]; exact hp.typed _
  · intro k hk w hw
    have hv := hp.valid k hk w (persist F hF ext hk hw)
    by_cases h : k = j
    · subst k
      rw [top]
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hv.2
      exact ⟨(he w hv.1).1,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    rw [off _ h]; exact hv
  · rw [top]; exact eq

def projection (T : Presentation F α) (ha : Order.succ 0 ≤ α) (live : Nonvacuous F α) :
    Continuum.Projection (Cond F T) (AddReals (Index τ)) where
  proj p := C.bits (p.plan.data (Order.succ 0)).block
  mono := by
    intro p q le
    obtain ⟨w,hw⟩ := live 0 ((Order.lt_succ 0).trans_le ha) _ (empty_good F 0)
    have active (x : Cond F T) : F.admits (Order.succ 0) w x.plan := by
      have weak : Through F 0 (bare ∅) x.plan := by
        obtain ⟨r,hr,hrx,_⟩ := restrict F T.persistent (show 0 ≤ α from zero_le) x.good
        rwa [unique_zero F hr] at hrx
      exact admits_succ F T.persistent weak hw
    exact C.mono w _ _ (p.good.valid _ ha w (active p)).1 (q.good.valid _ ha w (active q)).1
      ((le _ ha).2.2 w (active p))
  lift := by
    intro p r le
    obtain ⟨q,hq,hqp,eq⟩ := C.extend T.persistent ha p.good r le
    obtain ⟨u,rfl⟩ := T.cover hq
    exact ⟨u,hqp,eq.le⟩

end FirstCohen

variable {P : Type} [Preorder P]

/-- Pairwise distinct subsets of ω on every cone. -/
def SeparateReals (P : Type) [Preorder P] (τ : Cardinal.{0}) : Prop :=
  ∃ f : Index τ → Index ℵ₀ → Value P, ∀ p : P, ∀ i j, i ≠ j →
    ∃ q ≤ p, ∃ n, (f i n).atCond q ∧ (f j n).no.atCond q

theorem cohen_reals (π : Continuum.Projection P (AddReals (Index τ))) :
    SeparateReals P τ := by
  obtain ⟨e⟩ := (le_def _ _).mp ((mk_nat.le).trans (mk_ord_toType ℵ₀).ge)
  let bit (i : Index τ) (n : ℕ) := Value.close fun p => (π.proj p).val (i,n) = some true
  let f (i : Index τ) := Function.extend e (bit i) (fun _ => ⊥)
  refine ⟨f,?_⟩
  intro p i j ne
  obtain ⟨u,hu,n,hi,hj⟩ := Continuum.Cohen.separate (π.proj p) i j ne
  obtain ⟨q,hq,hqu⟩ := π.lift _ _ hu
  refine ⟨q,hq,e n,?_⟩
  unfold f
  rw [e.injective.extend_apply,e.injective.extend_apply]
  constructor
  · intro r hr
    have hru := (π.mono hr).trans hqu
    exact ⟨r,le_rfl,(hru (i,n) (by simp [Continuum.Cohen.supp,hi])).trans hi⟩
  · intro r hr h
    obtain ⟨t,ht,yes⟩ := h r le_rfl
    have htu := (π.mono (ht.trans hr)).trans hqu
    have no := (htu (j,n) (by simp [Continuum.Cohen.supp,hj])).trans hj
    exact Bool.false_ne_true (Option.some.inj (no.symm.trans yes))

theorem prefix_world (hF : Persistent F) (live : Nonvacuous F α)
    (p : Plan A L) (hp : Good F α p) {i : O} (hi : i < α) :
    ∃ w, F.admits (Order.succ i) w p := by
  obtain ⟨r,hr,hrp,_⟩ := restrict F hF hi.le hp
  obtain ⟨w,hw⟩ := live i hi r hr
  exact ⟨w,admits_succ F hF hrp hw⟩

theorem shape_bounds (hF : Persistent F) (lt : ℵ₁ < θ) (live : Nonvacuous F θ.ord)
    (heights : CountableHeights F θ.ord) : ShapeBounds F θ := by
  refine ⟨fun k hk x hx => (heights k hk x hx).trans (ord_lt_ord.mpr lt),?_⟩
  intro p hp k hk ne
  obtain ⟨s,hs,off⟩ := hp.data
  obtain ⟨i,rfl⟩ := (hs k (by_contra fun h => ne (off k h))).2
  exact prefix_world hF live p hp ((Order.lt_succ i).trans hk)

/-- Boolean-graph form of the cardinal conclusions, including a small
presentation of the final preorder. -/
structure Outcome (P : Type) [Preorder P] (θ τ : Cardinal.{0}) : Prop where
  size : #P ≤ τ
  chain : Continuum.ChainCondition θ P
  second : SecondUncountable P θ
  preserves : ∀ κ ≥ θ, Preserved P κ
  upper : Enumerates P ℵ₀ τ
  lower : SeparateReals P τ

theorem cardinal_result (hF : Persistent F) (reg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (le : θ < τ) (pow : ∀ ρ < θ, τ ^ ρ ≤ τ)
    (a : O → Cardinal.{0}) (inc : Monotone a)
    (small : ∀ α < θ.ord, a α < θ ∧ SmallLevel F α (a α))
    (blocks : ∀ i, Order.succ i < θ.ord → CC F i (a i) → BlockCC F i (a (Order.succ i)))
    (models : Rich F θ.ord) (live : Nonvacuous F θ.ord) (heights : CountableHeights F θ.ord)
    (labels : Lists τ (Set.univ : Set L)) (C : FirstCohen F τ) :
    ∃ T : Presentation F θ.ord, Outcome (Cond F T) θ τ := by
  have lt := aleph0_lt_aleph_one.trans hθ
  have cc := (iterate_cc F hF reg hθ hpow a inc small blocks).2
  have levels := levels_of_small F le.le (fun i hi => ⟨a i,small i hi⟩)
  obtain ⟨T,sz,_⟩ := alphabet reg lt le.le pow (shape_bounds hF hθ live heights)
    levels labels hF le_rfl cc
  obtain ⟨second,above⟩ := identify T models heights reg hθ cc
  have pos : 0 < θ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans lt)
  exact ⟨T,sz,T.chain cc,second,above,
    reals_enumerated (lt.trans le).le le.le pow sz (T.chain cc) lt,
    cohen_reals (C.projection T (Order.succ_le_of_lt pos) live)⟩

end
end Moore.Iteration


