import Neutral.Pins
import Moore.PsiScan

/-! Singular target bookkeeping. Use one label per countable local
decision record and one full ladder completion per consistent request.
None of the hypotheses require all names to be globally enumerated. -/
namespace Neutral.Local
open Moore Moore.Iteration Moore.PsiBool Set Cardinal
open Continuum (Index Value)
open Continuum.BooleanTest (pull)
open scoped Classical
noncomputable section

variable {P S : Type} [Preorder P] [Preorder S] {θ τ : Cardinal.{0}}

def CoversWords (b : Index τ → ℕ → Value P) : Prop :=
  ∀ (X : ℕ → Value P) (p : P), ∃ q ≤ p, ∃ i, ∀ n, Stable q (b i n) (X n)

structure Books (P : Type) [Preorder P] (τ : Cardinal.{0}) where
  word : Index τ → ℕ → Value P
  tables : Index τ → Iteration.Table P
  words : CoversWords word
  rows : LocalCatalog tables

theorem books (h : Traces P) (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #P ≤ τ) :
    Nonempty (Books P τ) := by
  have sz : #(Codes P ℕ) ≤ #(Index τ) :=
    (small (aleph0_lt_aleph_one.le.trans inf) pow size).trans_eq (mk_ord_toType τ).symm
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp sz
  have : Nonempty (Codes P ℕ) := ⟨fun _ => ⟨∅,by simp⟩⟩
  obtain ⟨L,good⟩ := catalog h inf pow size
  refine ⟨⟨fun i => interpret (Function.invFun f i),L,?_,good⟩⟩
  intro X p
  obtain ⟨q,l,t,a⟩ := local_name h X p
  exact ⟨q,l,f t,by simp only [Function.leftInverse_invFun f.injective t]; exact a⟩

theorem write_transfer {key : PsiBool.Word P} {f g : ℕ → Value P}
    (p : P) (h : ∀ n, Stable p (f n) (g n)) (a : PsiBool.Writes key f) :
    ∃ q ≤ p, ∃ w : PsiBool.Data P,
      let v := data ⊥ (unary (letters g)) (unary key) w
      (main v).atCond q ∧ (sides v).atCond q := by
  obtain ⟨q,l,w,b,c⟩ := a p
  have sm := sides_stable (p := p) (t := ⊥) (u := ⊥) (r := letters f) (f := letters g)
    (fun n _ => h (PsiBool.number n)) (unary key) w
  exact ⟨q,l,w,b,(sm q l).mp c⟩

theorem writes (π : Continuum.Projection P S) (B : Books S τ)
    {key : PsiBool.Word P} (s : ∀ k, PsiBool.Writes key (fun n => pull π (B.word k n)))
    {r : ℕ → Value P} {x : ℕ → Value S}
    (e : ∀ n p, (r n).atCond p ↔ (x n).atCond (π.proj p)) : PsiBool.Writes key r := by
  intro p
  obtain ⟨t,u,k,hk⟩ := B.words x (π.proj p)
  obtain ⟨q,l,m⟩ := π.lift p t u
  have h (n) : Stable q (pull π (B.word k n)) (r n) :=
    fun v b => (hk n _ ((π.mono b).trans m)).trans (e n v).symm
  obtain ⟨v,b,w,k⟩ := write_transfer q h (s k)
  exact ⟨v,b.trans l,w,k⟩

open Moore.Traces
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}

theorem outcome (hF : Persistent F) (reg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (le : θ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ)
    (a : Moore.Traces.O → Cardinal.{0}) (inc : Monotone a)
    (small : ∀ α < θ.ord, a α < θ ∧ SmallLevel F α (a α))
    (blocks : ∀ i, Order.succ i < θ.ord → CC F i (a i) → BlockCC F i (a (Order.succ i)))
    (models : Rich F θ.ord) (live : Nonvacuous F θ.ord) (heights : CountableHeights F θ.ord)
    (labels : Lists τ (Set.univ : Set L)) (C : FirstCohen F τ) :
    ∃ T : Presentation F θ.ord, Outcome (Cond F T) θ τ := by
  have lt := aleph0_lt_aleph_one.trans hθ
  have cc := (iterate_cc F hF reg hθ hpow a inc small blocks).2
  have levels := levels_of_small F le (fun i hi => ⟨a i,small i hi⟩)
  obtain ⟨T,sz⟩ := present hF (plan_bound F reg lt le pow (shape_bounds hF hθ live heights)
    levels labels le_rfl)
  obtain ⟨second,above⟩ := identify T models heights reg hθ cc
  have pos : 0 < θ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans lt)
  exact ⟨T,sz,T.chain cc,second,above,
    enumerates_of_rich T models (lt.le.trans le) pow sz,
    cohen_reals (C.projection T (Order.succ_le_of_lt pos) live)⟩


variable {T : Presentation F θ.ord} {R : ∀ j : Index θ, Presentation F j.toOrd.val}

/-- These are the local hypotheses at a stage. The row carrier is allowed
to be large, as in the original series construction. -/
structure Stage (T : Presentation F θ.ord) {α : Moore.Traces.O} (R : Presentation F α)
    (π : Restriction T R) (b : Books (Cond _ R) τ) (E : Template) where
  a : Ord
  bCut : Ord
  c : Ord
  high : Ordinal.omega 1 < a
  ab : a < bCut
  bc : bCut < c
  below : c < θ.ord
  X : Type u
  rows : Rows (Cond F T) X a bCut c E.key
  tests : ∀ i, rows.Tail (fun t => pull π.map (b.tables i t))
  write : ∀ i, PsiBool.Writes (groundKey (Cond F T) E) (fun n => pull π.map (b.word i n))

theorem supply (reg : θ.IsRegular) (high : ℵ₁ < θ) (cc : CC F θ.ord θ)
    (π : ∀ j : Index θ, Restriction T (R j))
    (b : ∀ j, Books (Cond F (R j)) τ) (E : Template)
    (st : ∀ a < θ.ord, ∃ j, a ≤ j.toOrd.val ∧ Nonempty (Stage T (R j) (π j) (b j) E)) :
    ScheduledSupply (Cond F T) θ := by
  apply PsiBool.combine
  intro r C good
  have inf := aleph0_lt_aleph_one.trans high
  obtain ⟨a,ha,hr⟩ := name_local reg inf cc (mk_nat.trans_lt inf) r
  obtain ⟨d,hd,ht⟩ := name_local reg inf cc (table_size.trans_lt high) C
  obtain ⟨j,l,⟨s⟩⟩ := st _ (max_lt ha hd)
  obtain ⟨x,hx⟩ := hr _ (max_le_iff.mp l).1 j.toOrd.property.le _ (π j)
  obtain ⟨Y,hy⟩ := ht _ (max_le_iff.mp l).2 j.toOrd.property.le _ (π j)
  have g := reflect_ladder (π j) j.toOrd.property.le good hy
  let rows := s.rows.series (π j).map (b j).rows s.tests g hy
  exact ⟨_,rows.reads E rfl good s.high s.ab s.bc s.below,writes (π j).map (b j) s.write hx⟩

/-- The same Boolean conclusions as for the old schedule, conditional on
the indicated local stage certificates and the iteration outcome. -/
theorem closed [Nonempty (Cond F T)] (reg : θ.IsRegular) (high : ℵ₁ < θ) (cc : CC F θ.ord θ)
    (π : ∀ j : Index θ, Restriction T (R j))
    (b : ∀ j, Books (Cond F (R j)) τ) (E : Template)
    (st : ∀ a < θ.ord, ∃ j, a ≤ j.toOrd.val ∧ Nonempty (Stage T (R j) (π j) (b j) E))
    (o : Outcome (Cond F T) θ τ) (lt : θ < τ) :
    Fol.boolean_realize_sentence (_root_.V (Value (Cond F T)))
      (PhiTree.Boolean.closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Cond F T)))
      (Continuum.SmallName.Internal.atMost 2) = ⊥ ∧
    PhiTree.Boolean.continuumEq (Cond F T) τ = ⊤ :=
  scheduled_closed o lt (supply reg high cc π b E st)

end
end Neutral.Local
