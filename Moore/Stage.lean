import Moore.Density
import Moore.Guards
import Moore.Predense

/-!
Actual interpretation of the successor frame by ordinal oscillations.
A member of J is a syntactic label in the prefix extension. Distinct
labels may denote the same ladder table. The two local requirements
are dense below the presence of each actual node, with no tests at bottom.
-/
namespace Moore.Successor
noncomputable section
open Set Ordinal Reading
open scoped Classical

variable {X A J : Type} [PartialOrder X] [OrderBot X]
variable {a b c : Ordinal.{0}} {hc : ω₁ < c} {K : Key}

structure Stage (X A J : Type) [PartialOrder X] [OrderBot X]
    (a b : Ordinal.{0}) {c : Ordinal.{0}} (hc : ω₁ < c) (K : Key) where
  body : X → Set A
  mono : Monotone body
  stamp : c.ToType → A
  label : J → LadderTable
  ht : X → I
  inc : StrictMono ht
  node : X → Set c.ToType
  proj : ∀ x i, i ∈ node x ↔ stamp i ∈ body x
  count : ∀ x, x ≠ ⊥ → (node x).Countable
  initial : ∀ x, x ≠ ⊥ → InitialMu (node x)
  align : ∀ x, x ≠ ⊥ → (ht x).toOrd.val = otp (node x) ω₁
  pair : ∀ j x y, x ≠ ⊥ → x < y → PairOK (label j) a b (node x) (node y)
  target : X → Word
  present : ∀ j x, x ≠ ⊥ → Presents (oscillation (label j) a b c hc) (node x) (target x) K
  ladders : ∀ j x, x ≠ ⊥ → LadderAt (label j) (otp (node x) ω₁)

namespace Stage
variable (P : Stage X A J a b hc K)

def frame : Frame X A (J × I) where
  body := P.body
  mono := P.mono
  pass y t x := t.2 < P.ht x → Pass (P.label t.1) a b hc (P.node x) (P.node y) (P.target y)

theorem monotone : Monotone P.node := by
  intro x y le z hz
  exact (P.proj y z).mpr (P.mono le ((P.proj x z).mp hz))

theorem stamp_height {y : X} (ne : y ≠ ⊥) (i : I) :
    embedCut hc i ∈ P.node y ↔ i < P.ht y := by
  have e : (embedCut hc i).toOrd.val = i.toOrd.val := by simp [embedCut,ToType.toOrd]
  rw [(P.initial y ne).2 _ (e.trans_lt i.toOrd.property),e,← P.align y ne]
  exact ToType.mk.symm.lt_iff_lt

abbrev Step (X A J : Type) := Data X A (J × I)

variable {q : Step X A J} {y : X}

theorem request_test (h : Valid P.frame q) (hy : y ∈ q.nodes) (ne : y ≠ ⊥) (j : J) :
    ∃ r, Valid P.frame r ∧ Ext r q ∧ ∃ t < P.ht y, (j,t) ∈ r.tests y :=
  test_dense h hy ne P.ht P.inc (fun t => (j,t)) fun _ _ le lt => (le.not_gt lt).elim

/-- Meeting precisely the coverage, decoration, and test requests. -/
structure Meets (G : Set (Step X A J)) : Prop extends Filtered P.frame G where
  covers : ∀ z, ∃ x ∈ unionNodes G, z ∈ P.node x
  decor : ∀ x ∈ unionNodes G, ∀ z ∈ P.node x,
    ∃ q ∈ G, ∃ p ∈ q.nodes, p < x ∧ P.stamp z ∈ q.dec p
  tests : ∀ x ∈ unionNodes G, ∀ j : J,
    ∃ q ∈ G, x ∈ q.nodes ∧ ∃ t < P.ht x, (j,t) ∈ q.tests x

variable {P} {G : Set (Step X A J)}

theorem Meets.enumerated (h : P.Meets G) :
    ∃ f : I → X, StrictMono f ∧ range f = unionNodes G := by
  apply h.toFiltered.enumerate (fun x => (P.ht x).toOrd.val)
    (fun _ _ lt => ToType.mk.symm.strictMono (P.inc lt))
    (fun x _ => (P.ht x).toOrd.property)
  intro i
  obtain ⟨x,hx,hmem⟩ := h.covers (embedCut hc i)
  exact ⟨x,hx,ToType.mk.symm.strictMono ((P.stamp_height hx.1 i).mp hmem)⟩

theorem Meets.continuous (h : P.Meets G) {f : I → X} (inc : StrictMono f)
    (full : range f = unionNodes G) (δ : I) (hl : Limit δ)
    (z : c.ToType) (hz : z ∈ P.node (f δ)) : ∃ i < δ, z ∈ P.node (f i) := by
  have occ (i : I) : f i ∈ unionNodes G := full ▸ mem_range_self i
  obtain ⟨q,hq,p,hp,lt,guard⟩ := h.decor (f δ) (occ δ) z hz
  obtain ⟨i,lo,hi⟩ : ∃ i < δ, p < f i := by
    by_cases e : p = ⊥
    · obtain ⟨i,li⟩ := hl.1
      exact ⟨i,li,e.trans_lt (bot_lt_iff_ne_bot.mpr (occ i).1)⟩
    · have mem : p ∈ unionNodes G := ⟨e,q,hq,hp⟩
      rw [← full] at mem
      obtain ⟨j,rfl⟩ := mem
      have jl : j < δ := lt_of_not_ge (fun u => lt.not_ge (inc.monotone u))
      obtain ⟨i,ji,id'⟩ := hl.2 j jl
      exact ⟨i,id',inc ji⟩
  obtain ⟨_,w,hw,iw⟩ := occ i
  obtain ⟨r,hr,u,v⟩ := h.directed q hq w hw
  exact ⟨i,lo,(P.proj _ _).mpr ((h.good _ hr).contain p (u.nodes hp) _ (v.nodes iw)
    hi (u.dec _ hp guard))⟩

/-- A single filtration of c works for every label in the block. -/
theorem Meets.reads (h : P.Meets G) (j : J) : PrefixReads (P.label j) a b c hc K := by
  obtain ⟨f,inc,full⟩ := h.enumerated
  have occ (i : I) : f i ∈ unionNodes G := full ▸ mem_range_self i
  let F : Reading.Chain c.ToType := {
    node := fun i => P.node (f i)
    mono := P.monotone.comp inc.monotone
    count := fun i => P.count _ (occ i).1
    cover := by
      intro z
      obtain ⟨x,hx,hz⟩ := h.covers z
      rw [← full] at hx
      obtain ⟨i,rfl⟩ := hx
      exact ⟨i,hz⟩
    cont := h.continuous inc full }
  refine ⟨F,fun i => P.initial _ (occ i).1,?_,?_⟩
  · intro u v lt
    exact (P.pair j _ _ (occ u).1 (inc lt)).below
  intro δ hl
  obtain ⟨q,hq,hδ,t,ht,htq⟩ := h.tests _ (occ δ) j
  obtain ⟨i,hi,ti⟩ := h.continuous inc full δ hl (embedCut hc t)
    ((P.stamp_height (occ δ).1 t).mpr ht)
  refine ⟨P.ladders j _ (occ δ).1,P.target (f δ),P.present j _ (occ δ).1,i,hi,?_⟩
  intro k hk ik
  obtain ⟨ne,w,hw,kw⟩ := occ k
  obtain ⟨r,hr,u,v⟩ := h.directed q hq w hw
  have lt := (P.stamp_height (occ i).1 t).mp ti
  exact (h.good _ hr).test _ (v.nodes kw) _ (u.nodes hδ) (inc hk) ne (j,t)
    (u.tests _ hδ htq) (lt.trans (P.inc (inc ik)))

/-- Openness with one upper test includes the case where the old
lower node did not trigger the test. -/
theorem open_at (P : Stage X A J a b hc K) {x z : X} (ne : x ≠ ⊥) (lt : x < z)
    (t : J × I) (ok : P.frame.pass z t x) :
    ∃ b' : Finset A, ↑b' ⊆ P.body x ∧
      ∀ y, y ≠ ⊥ → y ≤ x → ↑b' ⊆ P.body y → P.frame.pass z t y := by
  obtain ⟨g,hf,hg,eq⟩ := Reading.guard hc (P.pair t.1 x z ne lt)
  let r := (hf.image P.stamp).toFinset
  have sub (v : X) : (↑r : Set A) ⊆ P.body v ↔ g ⊆ P.node v := by
    simp only [r,Set.Finite.coe_toFinset, image_subset_iff]
    exact ⟨fun h a ha => (P.proj v a).mpr (h ha),fun h a ha => (P.proj v a).mp (h ha)⟩
  refine ⟨r,(sub x).mpr hg,?_⟩
  intro y ny yx s trig
  exact (eq _ (P.initial y ny) ((sub y).mp s) (P.monotone yx) _).mpr
    (ok (trig.trans_le (P.inc.monotone yx)))

theorem open_all (h : Valid P.frame q) {x : X} (hx : x ∈ q.nodes) (ne : x ≠ ⊥) :
    ∃ b' : Finset A, ↑b' ⊆ P.body x ∧
      ∀ y, y ≠ ⊥ → y ≤ x → ↑b' ⊆ P.body y →
        ∀ z ∈ q.nodes, x < z → ∀ t ∈ q.tests z, P.frame.pass z t y := by
  let Z := q.nodes.filter (x < ·)
  let H := Σ z : Z, ↥(q.tests z.val)
  have test (i : H) := h.test x hx i.1.val (Finset.mem_filter.mp i.1.property).1
    (Finset.mem_filter.mp i.1.property).2 ne i.2.val i.2.property
  choose g sub eq using fun i : H => P.open_at ne
    (Finset.mem_filter.mp i.1.property).2 i.2.val (test i)
  let r := Finset.univ.biUnion g
  refine ⟨r,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    exact sub i hi
  intro y ny le gsub z hz xz t ht
  let i : H := ⟨⟨z,Finset.mem_filter.mpr ⟨hz,xz⟩⟩,⟨t,ht⟩⟩
  exact eq i y ny le (fun _ he => gsub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩))

variable {m : X}

/-- The simultaneous lemma supplies a countable projection W. The
definition only asks for unthresholded agreement at that projection. -/
structure TopRegion (P : Stage X A J a b hc K) (q : Step X A J) (m : X)
    (W : Set c.ToType) : Prop where
  sub : W ⊆ P.node m
  ok : ∀ t ∈ q.tests m, PairOK (P.label t.1) a b W (P.node m)
  hits : ∀ t ∈ q.tests m, Pass (P.label t.1) a b hc W (P.node m) (P.target m)

variable {W : Set c.ToType}

theorem TopRegion.finite_guard (r : TopRegion P q m W) :
    ∃ b' : Finset A, ↑b' ⊆ P.body m ∧ ↑b' ⊆ P.stamp '' W ∧
      ∀ y, P.node y ⊆ W → y ≠ ⊥ → y < m → ↑b' ⊆ P.body y →
        ∀ t ∈ q.tests m, P.frame.pass m t y := by
  obtain ⟨g,hf,hg,eq⟩ := Reading.finite_guards hc
    (fun i : q.tests m => P.label i.val.1) (fun _ => P.node m)
    (fun i => r.ok _ i.property)
  let b' := (hf.image P.stamp).toFinset
  have sub : (↑b' : Set A) ⊆ P.stamp '' W := by
    rw [show (↑b' : Set A) = P.stamp '' g from Set.Finite.coe_toFinset _]
    exact image_mono hg
  refine ⟨b',sub.trans ?_,sub,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (P.proj _ _).mp (r.sub hz)
  intro y ys ny _ bs t ht _
  have gy : g ⊆ P.node y := by
    intro z hz
    apply (P.proj y z).mpr
    apply bs
    rw [show (↑b' : Set A) = P.stamp '' g from Set.Finite.coe_toFinset _]
    exact mem_image_of_mem P.stamp hz
  exact (eq _ (P.initial y ny) gy ys ⟨t,ht⟩ _).mpr (r.hits t ht)


open Continuum
variable {S : Type} [Preorder S] {D : Step X A J → S → Prop}

/-- The family of regions associated with the chosen selector. It uses
only the old lower data, the guards in R, and the finite pattern. -/
def GuardDomain (P : Stage X A J a b hc K) (q : Step X A J) (m : X)
    (b₀ : Finset A) (W : Set c.ToType) : Set A :=
  (↑b₀ : Set A) ∪ (⋃ x ∈ q.nodes, ⋃ (_ : x < m), P.body x) ∪ P.stamp '' W

/-- Choose L using selector_exists inside the ambient model before fixing q. -/
theorem master (h : Master P.frame q m) (L : Selector P.frame D) (d : DensePairs P.frame D)
    {accept : Step X A J → S → Prop}
    (regions : ∀ b₀ : Finset A, ↑b₀ ⊆ P.body m →
      ∃ W, TopRegion P q m W ∧
        ∀ g : X → Finset A, (∀ p ∈ q.nodes, p < m → ↑(g p) ⊆ P.GuardDomain q m b₀ W) →
          ∀ l ∈ q.nodes, l < m →
            ClosedAt L (trim q m g false) l m (fun y => P.node y ⊆ W) accept)
    (s : S) : ∃ v u, D v u ∧ accept v u ∧ Compatible s u ∧
      ∃ r, Valid P.frame r ∧ Ext r q ∧ Ext r v := by
  obtain ⟨b₀,hb₀,e₀⟩ := open_all h.toValid h.mem h.actual
  obtain ⟨W,top,closed⟩ := regions b₀ hb₀
  obtain ⟨b',hb',hw,ec⟩ := top.finite_guard
  let R := P.GuardDomain q m b₀ W
  have op : ∀ x ∈ q.nodes, x ≠ ⊥ → x ≤ m → ∃ b : Finset A, ↑b ⊆ P.body x ∧ ↑b ⊆ R ∧
      ∀ y, y ≠ ⊥ → y ≤ x → ↑b ⊆ P.body y →
      ∀ z ∈ q.nodes, m ≤ z → x < z → ∀ t ∈ q.tests z, P.frame.pass z t y := by
    intro x hx ne le
    rcases le.eq_or_lt with eq|lt
    · subst x
      exact ⟨b₀,hb₀,fun _ hx => Or.inl (Or.inl hx),
        fun y ny l g z hz _ => e₀ y ny l g z hz⟩
    obtain ⟨b,hb,e⟩ := open_all h.toValid hx ne
    refine ⟨b,hb,?_,fun y ny l g z hz _ => e y ny l g z hz⟩
    intro t ht
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨x,hx,mem_iUnion.mpr ⟨lt,hb ht⟩⟩))
  obtain ⟨g,hg,gr⟩ := make_shields (zone := fun y => P.node y ⊆ W) h R op
    ⟨b',hb',fun _ h' => Or.inr (hw h'),ec⟩
  exact predense h L d hg (closed g gr) s

end Stage
end
end Moore.Successor
