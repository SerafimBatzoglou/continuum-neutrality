import PaperII.HighRandomSelector
import PaperII.HighPredictions
import PaperII.HighPathJoint

/-! # The wide forcing for the first sentence

A condition has a prefix stem and a name for a positive event in a
coin algebra. The generic filter of HighRandomGeneric is a filter on
possible prefix evaluations. Countably many demands can be imposed
simultaneously on such evaluations. Theorem HighRandom.realize depicts
each Boolean value of the two-step order by a single event name.

The prediction premise gives a named array of columns. For each of
their finite cylinders E and each integer N, the test in HighRandomBest
maximizes N times the probability of E intersected with the test, minus
the probability of the test. In HighRandomHulls one prefix master puts
all approximating tests for rows below a suitable limit in the earlier
algebra. Summable errors give exact maximizers by HighRandomCharge.
Only countably many generators are needed at that limit. HighRandomHahn
extends the inequalities from their algebra to the generated sigma
algebra in the generic fibres. The width lemma now gives the countable
list of HighRandomSelector, one member of which succeeds on a stronger
condition. The NOR circuit and the compact reading deliver the actual
fields of the bounded matrix there.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

open Probability

open HighPath Cardinal
variable {θ τ : Cardinal.{0}}
theorem supply (prop : PhiTree.Proper P) (u : HighPath.Answers P θ) :
    DBool.Supply (Cond P X) θ := by
  intro D s a m
  obtain ⟨rfl,e⟩ := DBool.legal m
  have tr := Neutral.Local.of_proper prop
  obtain ⟨W,K,k,g⟩ := predictions tr e
  obtain ⟨b,l,δ,h,F,r,y⟩ := respond tr prop W K k g
  have n := (DBool.legal (Value.down _ l m)).2
  obtain ⟨i,j,z,d,v,x⟩ := deliver u tr n h F r y
  exact ⟨b,l,i,j,z,lv δ,d,v,x⟩

theorem dependency [Nonempty P] (prop : PhiTree.Proper P) (u : HighPath.Answers P θ)
    (o : Iteration.Outcome (Cond P X) θ τ) :
    Neutral.Boolean.Forces (Cond P X) Dependency.dClaim :=
  DBool.closed o (supply prop u)

theorem wide {θ : K} (g : Scheme θ) (h : θ.IsInaccessible)
    (cert : ∀ X : Type, ℵ₁ ≤ #X →
      let _ := (Forest.program g).run.last
      Neutral.WeakTree.Certified (Cond (Weak.Poset θ) X)) :
    Product.Above θ PaperII.P := by
  let _ := (Forest.program g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have m := (Forest.program g).outcome h (Scheme.compact_adds (Forest.adds g))
  have prop := ((Forest.program g).prepared h).2.1
  have tr := Neutral.Local.of_proper prop
  intro μ l e
  have o := outcome tr h ⟨m.chain,m.second⟩ m.size l.le e.le
  have z : ℵ₁ ≤ #(Space μ) := by
    apply (aleph_one_le_iff.mpr (h.aleph0_lt.trans l)).trans
    have y : #(Index μ) ≤ #(Space μ) :=
      mk_le_of_injective (f := fun i => (0,i)) (fun _ _ t => (Prod.mk.inj t).2)
    exact (mk_ord_toType μ).ge.trans y
  have tree := Forest.phi o (cert (Space μ) z)
  have dep := dependency prop (answers (Forest.scheme g) h) o
  exact ⟨_,_,_,⟨o.chain,o.second⟩,o.upper,o.lower,Neutral.Boolean.first_large o tree dep⟩

end
end PaperII.HighRandom
