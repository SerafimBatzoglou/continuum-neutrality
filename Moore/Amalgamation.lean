import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Countable
import Mathlib.Order.Zorn

/-!
Successor amalgamation with external tests. The bottom node belongs to
each chain. Decorations and tests away from the support are ignored.
The test predicate includes the implication from the threshold condition.
-/

namespace Moore.Successor
noncomputable section
open Set
open scoped Classical

variable {X A C : Type*} [PartialOrder X] [OrderBot X]

structure Frame (X A C : Type*) [PartialOrder X] where
  body : X → Set A
  mono : Monotone body
  pass : X → C → X → Prop

structure Data (X A C : Type*) where
  nodes : Finset X
  dec : X → Finset A
  tests : X → Finset C

variable (E : Frame X A C) (q : Data X A C)

structure Valid : Prop where
  base : ⊥ ∈ q.nodes
  noTest : q.tests ⊥ = ∅
  chain : ∀ x ∈ q.nodes, ∀ y ∈ q.nodes, x ≤ y ∨ y ≤ x
  contain : ∀ x ∈ q.nodes, ∀ y ∈ q.nodes, x < y → ↑(q.dec x) ⊆ E.body y
  test : ∀ x ∈ q.nodes, ∀ y ∈ q.nodes, x < y → x ≠ ⊥ →
    ∀ t ∈ q.tests y, E.pass y t x

structure Ext (v q : Data X A C) : Prop where
  nodes : q.nodes ⊆ v.nodes
  dec : ∀ x ∈ q.nodes, q.dec x ⊆ v.dec x
  tests : ∀ x ∈ q.nodes, q.tests x ⊆ v.tests x

variable {E q}

omit [PartialOrder X] [OrderBot X] in
theorem Ext.refl (q : Data X A C) : Ext q q :=
  ⟨Finset.Subset.refl _,fun _ _ => Finset.Subset.refl _,fun _ _ => Finset.Subset.refl _⟩

omit [PartialOrder X] [OrderBot X] in
theorem Ext.trans {v w : Data X A C} (a : Ext v q) (b : Ext q w) : Ext v w :=
  ⟨b.nodes.trans a.nodes,fun x hx => (b.dec x hx).trans (a.dec x (b.nodes hx)),
    fun x hx => (b.tests x hx).trans (a.tests x (b.nodes hx))⟩

theorem adjacent (h : Valid E q) {p : X}
    (hne : ∃ z ∈ q.nodes, p < z) :
    ∃ x ∈ q.nodes, p < x ∧ ∀ z ∈ q.nodes, p < z → x ≤ z := by
  obtain ⟨w,hw,lt⟩ := hne
  obtain ⟨x,hx,hmin⟩ := Finset.exists_minimal
    (s := q.nodes.filter (p < ·)) ⟨w,Finset.mem_filter.mpr ⟨hw,lt⟩⟩
  obtain ⟨hx',hpx⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hx',hpx,fun z hz hlt => ?_⟩
  exact (h.chain x hx' z hz).elim id (hmin (Finset.mem_filter.mpr ⟨hz,hlt⟩))

theorem preceding (h : Valid E q) {y : X} (hy : y ≠ ⊥) :
    ∃ p ∈ q.nodes, p < y ∧ ∀ z ∈ q.nodes, z < y → z ≤ p := by
  obtain ⟨x,hx,hmax⟩ := Finset.exists_maximal
    (s := q.nodes.filter (· < y)) ⟨⊥,Finset.mem_filter.mpr ⟨h.base,bot_lt_iff_ne_bot.mpr hy⟩⟩
  obtain ⟨hx',hpx⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hx',hpx,fun z hz hlt => ?_⟩
  exact (h.chain z hz x hx').elim id (hmax (Finset.mem_filter.mpr ⟨hz,hlt⟩))

structure Master (E : Frame X A C) (q : Data X A C) (m : X) : Prop extends Valid E q where
  mem : m ∈ q.nodes
  actual : m ≠ ⊥

variable {m : X}

structure Shields (E : Frame X A C) (q : Data X A C) (m : X)
    (zone : X → Prop) (g : X → Finset A) : Prop where
  fits : ∀ p ∈ q.nodes, p < m → ∀ z ∈ q.nodes, p < z → ↑(g p) ⊆ E.body z
  safe : ∀ p ∈ q.nodes, p < m → ∀ y, zone y → p < y → y < m →
    (∀ z ∈ q.nodes, p < z → y ≤ z) → ↑(g p) ⊆ E.body y →
    ∀ z ∈ q.nodes, m ≤ z → ∀ t ∈ q.tests z, E.pass z t y

/-- Finite openness at old nodes, and one intermediate region for m.
The two guards at the top play different roles. -/
theorem make_shields (h : Master E q m) {zone : X → Prop}
    (allowed : Set A)
    (op : ∀ x ∈ q.nodes, x ≠ ⊥ → x ≤ m → ∃ b : Finset A, ↑b ⊆ E.body x ∧ ↑b ⊆ allowed ∧
      ∀ y, y ≠ ⊥ → y ≤ x → ↑b ⊆ E.body y →
      ∀ z ∈ q.nodes, m ≤ z → x < z → ∀ t ∈ q.tests z, E.pass z t y)
    (cap : ∃ b : Finset A, ↑b ⊆ E.body m ∧ ↑b ⊆ allowed ∧
      ∀ y, zone y → y ≠ ⊥ → y < m → ↑b ⊆ E.body y →
        ∀ t ∈ q.tests m, E.pass m t y) :
    ∃ g, Shields E q m zone g ∧ (∀ p ∈ q.nodes, p < m → ↑(g p) ⊆ allowed) := by
  obtain ⟨a,ha,ar,cap'⟩ := cap
  have step (p : X) : ∃ b : Finset A, p ∈ q.nodes → p < m →
      ↑b ⊆ allowed ∧ (∀ z ∈ q.nodes, p < z → ↑b ⊆ E.body z) ∧
      ∀ y, zone y → p < y → y < m → (∀ z ∈ q.nodes, p < z → y ≤ z) →
        ↑b ⊆ E.body y → ∀ z ∈ q.nodes, m ≤ z → ∀ t ∈ q.tests z, E.pass z t y := by
    by_cases hh : p ∈ q.nodes ∧ p < m
    · obtain ⟨x,hx,hpx,least⟩ := adjacent h.toValid ⟨m,h.mem,hh.2⟩
      have hxm := least m h.mem hh.2
      obtain ⟨b,hb,br,hs⟩ := op x hx (ne_bot_of_gt hpx) hxm
      let d := if x = m then a else ∅
      have hd : (↑d : Set A) ⊆ E.body x := by
        by_cases e : x = m
        · simpa [d,e] using ha
        · simp [d,e]
      refine ⟨b ∪ d,fun _ _ => ⟨?_,?_,?_⟩⟩
      · rw [Finset.coe_union]
        apply union_subset br
        by_cases e : x = m
        · simpa [d,e] using ar
        · simp [d,e]
      · intro z hz hpz
        rw [Finset.coe_union]
        exact (union_subset hb hd).trans (E.mono (least z hz hpz))
      · intro y hy hpy hym fit sub z hz hmz
        rw [Finset.coe_union,union_subset_iff] at sub
        rcases (hxm.trans hmz).eq_or_lt with e | lt
        · have eq := le_antisymm hxm (hmz.trans_eq e.symm)
          have eq' : z = m := e.symm.trans eq
          rw [eq']
          apply cap' y hy (ne_bot_of_gt hpy) hym
          simpa [d,eq] using sub.2
        · exact hs y (ne_bot_of_gt hpy) (fit x hx hpx) sub.1 z hz hmz lt
    · exact ⟨∅,fun hp l => (hh ⟨hp,l⟩).elim⟩
  choose g hg using step
  exact ⟨g,⟨fun p hp l => (hg p hp l).2.1,fun p hp l => (hg p hp l).2.2⟩,
    fun p hp l => (hg p hp l).1⟩

def trim (q : Data X A C) (m : X) (g : X → Finset A) (keep : Bool) : Data X A C where
  nodes := q.nodes.filter (· < m)
  dec p := if p ∈ q.nodes ∧ p < m then q.dec p ∪ g p else ∅
  tests p := if keep ∧ p ∈ q.nodes ∧ p < m then q.tests p else ∅

variable {g : X → Finset A} {zone : X → Prop} {v w : Data X A C}

theorem trim_valid (h : Master E q m) (s : Shields E q m zone g) (keep : Bool) :
    Valid E (trim q m g keep) := by
  refine ⟨Finset.mem_filter.mpr ⟨h.base,bot_lt_iff_ne_bot.mpr h.actual⟩,
    by simp [trim,h.noTest],?_,?_,?_⟩
  · intro x hx y hy
    exact h.chain x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  · intro x hx y hy l
    have a := Finset.mem_filter.mp hx
    have b := Finset.mem_filter.mp hy
    simp only [trim, ite_eq_left a, Finset.coe_union]
    exact union_subset (h.contain x a.1 y b.1 l) (s.fits x a.1 a.2 y b.1 l)
  · intro x hx y hy l ne t ht
    have a := Finset.mem_filter.mp hx
    have b := Finset.mem_filter.mp hy
    apply h.test x a.1 y b.1 l ne t
    cases keep <;> simp [trim,b.1,b.2] at ht
    exact ht

omit [OrderBot X] in
theorem trim_ext (q : Data X A C) (m : X) (g : X → Finset A) :
    Ext (trim q m g true) (trim q m g false) :=
  ⟨Finset.Subset.refl _,fun _ _ => Finset.Subset.refl _,fun _ _ => by simp [trim]⟩

/-- In the application v is the condition reflected into R. -/
structure Inside (E : Frame X A C) (m : X) (zone : X → Prop) (v : Data X A C) : Prop where
  small : ∀ x ∈ v.nodes, x < m
  within : ∀ x ∈ v.nodes, zone x
  decor : ∀ x ∈ v.nodes, ↑(v.dec x) ⊆ E.body m

def joinAt (q v : Data X A C) (m : X) : Data X A C where
  nodes := q.nodes ∪ v.nodes
  dec x := if x < m then v.dec x else q.dec x
  tests x := if x < m then v.tests x ∪ (if x ∈ q.nodes then q.tests x else ∅) else q.tests x

def pattern (v : Data X A C) (l : X) := v.nodes.filter (· < l)

/-- External lower tests are preserved by the finite pattern. Tests
at and above m are protected by preceding decorations. -/
theorem amalgamate (h : Master E q m) (s : Shields E q m zone g)
    (hw : Valid E w) (ew : Ext w (trim q m g true))
    (hv : Valid E v) (ev : Ext v (trim q m g false)) (ins : Inside E m zone v)
    {l : X} (last : ∀ z ∈ q.nodes, z < m → z ≤ l)
    (pat : pattern v l = pattern w l) :
    Valid E (joinAt q v m) ∧ Ext (joinAt q v m) q ∧ Ext (joinAt q v m) v := by
  let u := joinAt q v m
  have old {x : X} (hx : x ∈ q.nodes) (a : x < m) :
      x ∈ v.nodes ∧ q.dec x ∪ g x ⊆ v.dec x := by
    have ht : x ∈ (trim q m g false).nodes := Finset.mem_filter.mpr ⟨hx,a⟩
    exact ⟨ev.nodes ht, by simpa only [trim,ite_eq_left (And.intro hx a)] using ev.dec x ht⟩
  have low {x : X} (hx : x ∈ u.nodes) (a : x < m) : x ∈ v.nodes :=
    (Finset.mem_union.mp hx).elim (fun e => (old e a).1) id
  have cases' {x : X} (hx : x ∈ u.nodes) :
      (x ∈ v.nodes ∧ x < m) ∨ (x ∈ q.nodes ∧ m ≤ x) := by
    rcases Finset.mem_union.mp hx with e|e
    · rcases (h.chain x e m h.mem).imp_left (fun a => a.eq_or_lt) with (a | a) | a
      · exact .inr ⟨e,a.ge⟩
      · exact .inl ⟨(old e a).1,a⟩
      · exact .inr ⟨e,a⟩
    · exact .inl ⟨e,ins.small x e⟩
  refine ⟨⟨Finset.mem_union_left _ h.base,
    by simp [joinAt,h.noTest,hv.noTest],?_,?_,?_⟩,
    ⟨Finset.subset_union_left,?_,?_⟩,⟨Finset.subset_union_right,?_,?_⟩⟩
  · intro x hx y hy
    rcases cases' hx with ⟨a,b⟩|⟨a,b⟩ <;> rcases cases' hy with ⟨c,d⟩|⟨c,d⟩
    · exact hv.chain x a y c
    · exact .inl (b.le.trans d)
    · exact .inr (d.le.trans b)
    · exact h.chain x a y c
  · intro x hx y hy xy
    rcases cases' hx with ⟨a,b⟩|⟨a,b⟩
    · simp only [joinAt,ite_eq_left b]
      rcases cases' hy with ⟨c,d⟩|⟨c,d⟩
      · exact hv.contain x a y c xy
      · exact (ins.decor x a).trans (E.mono d)
    · simp only [joinAt,ite_eq_right (not_lt_of_ge b)]
      rcases cases' hy with ⟨c,d⟩|⟨c,d⟩
      · exact (d.not_ge (b.trans xy.le)).elim
      · exact h.contain x a y c xy
  · intro x hx y hy xy ne t ht
    rcases cases' hy with ⟨c,d⟩|⟨c,d⟩
    · have a := low hx (xy.trans d)
      simp only [joinAt,ite_eq_left d,Finset.mem_union] at ht
      rcases ht with e|e
      · exact hv.test x a y c xy ne t e
      · by_cases hh : y ∈ q.nodes
        · have b : y ∈ (trim q m g true).nodes := Finset.mem_filter.mpr ⟨hh,d⟩
          have f : x ∈ pattern v l := Finset.mem_filter.mpr ⟨a,xy.trans_le (last y hh d)⟩
          rw [pat] at f
          apply hw.test x (Finset.mem_filter.mp f).1 y (ew.nodes b) xy ne t (ew.tests y b ?_)
          simpa [trim,hh,d] using e
        · simp [hh] at e
    · simp only [joinAt,ite_eq_right (not_lt_of_ge d)] at ht
      rcases cases' hx with ⟨a,b⟩|⟨a,b⟩
      · obtain ⟨p,hp,px,hmax⟩ := preceding h.toValid ne
        have pm := px.trans b
        have hp' := old hp pm
        refine s.safe p hp pm x (ins.within x a) px b ?_ ?_ y c d t ht
        · intro z hz pz
          rcases cases' (x := z) (Finset.mem_union_left v.nodes hz) with ⟨e,_⟩|⟨_,e⟩
          · rcases hv.chain x a z e with f|f
            · exact f
            · exact (f.eq_or_lt).elim (fun eq => eq.ge)
                (fun lt => (pz.not_ge (hmax z hz lt)).elim)
          · exact b.le.trans e
        · exact (Finset.coe_subset.mpr (Finset.subset_union_right.trans hp'.2)).trans
            (hv.contain p hp'.1 x a px)
      · exact h.test x a y c xy ne t ht
  · intro x hx
    by_cases lt : x < m
    · simp only [joinAt,ite_eq_left lt]
      exact Finset.subset_union_left.trans (old hx lt).2
    · simp [joinAt,lt]
  · intro x hx
    by_cases lt : x < m <;> simp [joinAt,lt,hx]
  · intro x hx
    simp [joinAt,ins.small x hx]
  · intro x hx
    simp [joinAt,ins.small x hx]

end
end Moore.Successor
