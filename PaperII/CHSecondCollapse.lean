import PaperII.CHSecondClosedCommon
import PaperII.CHSecondClosedTower
import PaperII.HighPathNamed
import Neutral.Collapse
/-! # Countably closed ground posets stay closed over a total prefix -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

namespace ClosedStep
open HighPath
open HighPath.Tag (before next after)
open Moore.Iteration.Skolem (Often)
open CHSecond.Stages (Base Lang)

variable (A : HighPath.Block P (Option E)) {p q : P} {x y : P × Option E}
  {a b : Option E} {m : Base P E} {C : Set (Base P E)}

variable {Y : Type} {S : Mix.System P Y}

def block (c : Mix.Coding S E) : Block P (Option E) where
  order := c.order
  top := none
  high _ _ := c.law.empty le_rfl
  base l := l.1
  same l _ := c.law.same l _
  restrict l := ⟨le_rfl,l.2⟩
  regular := by
    intro p f g d
    refine ⟨le_rfl,?_⟩
    intro q l x y a b
    apply Value.regular
    intro r k
    obtain ⟨t,j,w⟩ := d r (k.trans l)
    exact ⟨t,j,w.2 t le_rfl x y (Value.down _ (j.trans k) a) (Value.down _ (j.trans k) b)⟩
  choose := by
    intro I u h f
    obtain ⟨n,z⟩ := Named.together S.top u h (c.name ∘ f)
    obtain ⟨a,rfl⟩ := c.full n
    refine ⟨a,fun i => ⟨⟨le_rfl,?_⟩,⟨le_rfl,?_⟩⟩⟩
    · intro t l x y a b
      cases (c.name (f i)).single t x y ((z i t l x).mp a) b
      exact S.refl _ _
    intro t l x y a b
    cases (c.name (f i)).single t x y a ((z i t l y).mp b)
    exact S.refl _ _

variable [Preorder Y] [OrderTop Y]

theorem closed (tot : Total P) (cl : Split.Closed Y)
    (c : Mix.Coding (Named.check P Y) E) : (block c).Closed := by
  intro p f d
  let A := block c
  let R (t : P) (a : Option E) := ∀ n, A.order.le (t,a) (t,f n)
  have down (t u b a) (l : u ≤ t) (_ : A.order.le (u,b) (u,a))
      (k : A.order.le (u,a) (u,b)) (g : R t b) : R u a :=
    fun n => A.order.le_trans _ _ _ k (A.lower l (g n))
  have dense (t) (l : t ≤ p) : ∃ u ≤ t, ∃ a, R u a := by
    let D (n : ℕ) := {u : P | ∃ y, ((c.name (f n)).val y).atCond u}
    have k (n) : Dense (D n) := (c.name (f n)).total
    obtain ⟨u,m,h⟩ := together tot D k t
    have e (n) : ∃ y, ((c.name (f n)).val y).atCond u := by
      obtain ⟨r,⟨y,j⟩,b⟩ := h n
      exact ⟨y,Value.down _ b j⟩
    choose y g using e
    have anti : Antitone y := antitone_nat_of_succ_le fun n =>
      (d n).2 _ (m.trans l) _ _ (g (n+1)) (g n)
    obtain ⟨z,b⟩ := cl _ (range_nonempty y) (countable_range _) anti.isChain_range
    obtain ⟨a,v⟩ := c.full (.pure z)
    refine ⟨u,m,a,fun n => ⟨le_rfl,?_⟩⟩
    intro r o i j s w
    change ((c.name a).val i).atCond r at s
    rw [v] at s
    cases (show z = i from s)
    cases (c.name (f n)).single _ (y n) j (Value.down _ o (g n)) w
    exact b _ (mem_range_self _)
  obtain ⟨b,h⟩ := A.choose_dense p R down dense
  exact ⟨b,fun n => A.regular _ _ _ fun q l => (h q l).imp fun _ z => ⟨z.1,z.2 n⟩⟩

section Collapse
open Split

variable {X : Type}

local instance (X : Type) : OrderTop (Collapse X) where
  top := ⟨∅,countable_empty,by simp⟩
  le_top _ := empty_subset _

def collapse (P X : Type) [Preorder P] := Named.check P (Collapse X)

def assign (P X : Type) [Preorder P] : Mix.Assignment (collapse P X) Branches.Level X where
  bit p i x := Value.const P ((i,x) ∈ p.s)
  single _ _ _ _ _ a b := Collapse.fn _ a b
  down p q _ _ _ l m := (show p.s ⊆ q.s from l) m
  dense := by
    intro p x q
    obtain ⟨s,h,i,g⟩ := Collapse.hit p x
    exact ⟨q,le_rfl,s,i,h,g⟩

theorem size {ρ : Long.K} (r : Weak.Room ρ) (h : #X < ρ) :
    #(Collapse X) < ρ := by
  apply lt_of_le_of_lt _ (r.sets (r.prod (Branches.level_card.trans_lt r.high) h))
  apply mk_le_of_injective (f := Collapse.s)
  rintro ⟨s,_,_⟩ ⟨t,_,_⟩ e
  cases e
  rfl

theorem solution (tot : Total P) (c : Mix.Coding (collapse P X) E) :
    Towers.Common (inferInstance : Preorder P) c.order (Towers.generic inferInstance) ∧
    Towers.TowerStep (inferInstance : Preorder P) c.order ∧
    (Nonempty X → @Iteration.Surjects _ c.order (Index ℵ₁) X) := by
  have h := closed tot Collapse.closed c
  refine ⟨common _ h,tower_step _ h,?_⟩
  intro u
  rw [Index,ord_aleph]
  exact (assign P X).flatten c

end Collapse

end ClosedStep

end
end PaperII.Small
