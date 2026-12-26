import Moore.ChartSetup

/-!
# Finite guards below the master node

Reinterpret the fixed stage with the ladders obtained from its
external tests. This permits using the opening lemma even when
a threshold at the old node was inactive. Collect the open guards
at every actual node up to m, and all decorations strictly below m,
before choosing any sparse selector.
-/
namespace Moore.Iteration.Chart
open Traces Ordinal Reading Set Successor
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z} [PartialOrder B] [OrderTop B]
    {X Z J : Type} [PartialOrder X] [OrderBot X]
    {F : Language A L W B} {i : O}
    {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
    (V : Chart F i P) {w : W} {d : Stage.Step X Z J} {m : X} {E : J → LadderTable}

theorem chart_open
    (read : ∀ y ∈ d.nodes, y ≠ ⊥ → ∀ t ∈ d.tests y, ∀ x, x ≠ ⊥ → x < y →
      (F.read (Order.succ i) w (V.label t.1) (V.node y) (V.node x) ↔
        Pass (E t.1) a b hc (P.node x) (P.node y) (P.target y)))
    (pair : ∀ j x y, x ≠ ⊥ → x < y → PairOK (E j) a b (P.node x) (P.node y))
    (lad : ∀ x, x ≠ ⊥ → Game.Cuts.Ladders a b (P.node x) E)
    (h : Successor.Valid (V.frame w) d) {x : X} (hx : x ∈ d.nodes) (ne : x ≠ ⊥) :
    ∃ b' : Finset Z, ↑b' ⊆ P.body x ∧
      ∀ y, y ≠ ⊥ → y ≤ x → ↑b' ⊆ P.body y →
        ∀ z ∈ d.nodes, x < z → ∀ t ∈ d.tests z, (V.frame w).pass z t y := by
  let Q : Stage X Z J a b hc K := { P with
    label := E
    pair := pair
    present := fun j u hu => P.present j u hu
    ladders := fun j u hu => (lad u hu).mu j }
  have valid : Successor.Valid Q.frame d := by
    refine ⟨h.base,h.noTest,h.chain,h.contain,?_⟩
    intro u hu z hz l nu t ht trig
    exact (read z hz (ne_bot_of_gt l) t ht u nu l).mp (h.test u hu z hz l nu t ht trig)
  obtain ⟨b',sub,op⟩ := Stage.open_all valid hx ne
  refine ⟨b',sub,?_⟩
  intro y ny yx sub z hz xz t ht trig
  exact (read z hz (ne_bot_of_gt xz) t ht y ny (yx.trans_lt xz)).mpr
    (op y ny yx sub z hz xz t ht trig)

theorem guard_basis
    (read : ∀ y ∈ d.nodes, y ≠ ⊥ → ∀ t ∈ d.tests y, ∀ x, x ≠ ⊥ → x < y →
      (F.read (Order.succ i) w (V.label t.1) (V.node y) (V.node x) ↔
        Pass (E t.1) a b hc (P.node x) (P.node y) (P.target y)))
    (pair : ∀ j x y, x ≠ ⊥ → x < y → PairOK (E j) a b (P.node x) (P.node y))
    (lad : ∀ x, x ≠ ⊥ → Game.Cuts.Ladders a b (P.node x) E)
    (h : Successor.Master (V.frame w) d m) :
    ∃ B : Finset Z, ↑B ⊆ P.body m ∧ (∀ x ∈ d.nodes, x < m → ↑(d.dec x) ⊆ (↑B : Set Z)) ∧
      ∀ x ∈ d.nodes, x ≠ ⊥ → x ≤ m →
        ∃ b' : Finset Z, ↑b' ⊆ P.body x ∧ ↑b' ⊆ (↑B : Set Z) ∧
          ∀ y, y ≠ ⊥ → y ≤ x → ↑b' ⊆ P.body y →
            ∀ z ∈ d.nodes, x < z → ∀ t ∈ d.tests z, (V.frame w).pass z t y := by
  let L := d.nodes.filter fun x => x ≠ ⊥ ∧ x ≤ m
  let D := d.nodes.filter (· < m)
  have ex (u : L) := V.chart_open read pair lad h.toValid
    (Finset.mem_filter.mp u.property).1 (Finset.mem_filter.mp u.property).2.1
  choose g sg og using ex
  let B := Finset.univ.biUnion g ∪ D.biUnion d.dec
  refine ⟨B,?_,?_,?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with m₁ | m₂
    · obtain ⟨x,_,zx⟩ := Finset.mem_biUnion.mp m₁
      exact P.mono (Finset.mem_filter.mp x.property).2.2 (sg x zx)
    obtain ⟨x,hx,zx⟩ := Finset.mem_biUnion.mp m₂
    obtain ⟨n,l⟩ := Finset.mem_filter.mp hx
    exact h.contain x n m h.mem l zx
  · intro x n l z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨n,l⟩,hz⟩)
  intro x hx nx xm
  let u : L := ⟨x,Finset.mem_filter.mpr ⟨hx,nx,xm⟩⟩
  exact ⟨g u,sg u,fun _ ht =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,ht⟩),og u⟩

end
end Moore.Iteration.Chart
