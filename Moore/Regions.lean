import Moore.Stage
import Moore.GameClosure

/-!
# Selector-closed regions at the successor stage

Fix one internal selector. The family W used in the game is closed under
all projections selected from the old finite support with test-free data,
finite decorations and patterns below the last node. This family depends
only on the support below m and a finite subset of the body of m.
-/

namespace Moore.Successor.Stage
open Moore.Reading Moore.Game Set Ordinal
open scoped Classical
noncomputable section

variable {X A J S : Type} [PartialOrder X] [OrderBot X] [Preorder S]
  {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X A J a b hc K}
  {D : Step X A J → S → Prop} {q : Step X A J} {m : X}

def FiniteParts {Ω : Type} (Z : Set Ω) := {s : Finset Ω | ↑s ⊆ Z}

theorem parts_count {Ω : Type} {Z : Set Ω} (h : Z.Countable) : (FiniteParts Z).Countable := by
  let _ := h.to_subtype
  let f : Finset Z → Finset Ω := Finset.map ⟨Subtype.val,Subtype.val_injective⟩
  apply (countable_range f).mono
  intro t ht
  let e : t ↪ Z := ⟨fun x => ⟨x.val,ht x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Z => z.val) h)⟩
  refine ⟨t.attach.map e,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact i.property
  · intro hx
    exact Finset.mem_map.mpr ⟨e ⟨x,hx⟩,Finset.mem_map.mpr
      ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

/-- Test-free data are determined by decorations on the support. -/
structure Bare (N : Finset X) (R : Set A) (r : Step X A J) : Prop where
  nodes : r.nodes = N
  tests : ∀ x, r.tests x = ∅
  outside : ∀ x ∉ N, r.dec x = ∅
  decor : ∀ x ∈ N, ↑(r.dec x) ⊆ R

omit [PartialOrder X] [OrderBot X] in
theorem bare_count (N : Finset X) {R : Set A} (h : R.Countable) :
    {r : Step X A J | Bare N R r}.Countable := by
  let _ := (parts_count h).to_subtype
  let f : (N → ↥(FiniteParts R)) → Step X A J := fun d =>
    ⟨N,fun x => if hx : x ∈ N then (d ⟨x,hx⟩).val else ∅,fun _ => ∅⟩
  apply (countable_range f).mono
  rintro ⟨nodes,dec,tests⟩ ⟨hn,ht,ho,hd⟩
  change nodes = N at hn
  subst nodes
  refine ⟨fun x => ⟨dec x.val,hd _ x.property⟩,?_⟩
  have he : (fun x => if _ : x ∈ N then dec x else ∅) = dec := by
    funext x
    split
    · rfl
    · exact (ho x ‹_›).symm
  have ht' : tests = fun _ => ∅ := funext ht
  exact congrArg₂ (Data.mk N) he ht'.symm

/-- Allowed decorations with arbitrary stamped ordinals from the new region. -/
def allowed (P : Stage X A J a b hc K) (N : Finset X) (B : Finset A)
    (Z : Set c.ToType) : Set A :=
  (↑B : Set A) ∪ (⋃ x ∈ (↑N : Set X), P.body x) ∪ P.stamp '' Z

def outputs (P : Stage X A J a b hc K) (L : Selector P.frame D)
    (N : Finset X) (B : Finset A) (Z : Set c.ToType) : Set c.ToType :=
  ⋃ r ∈ {r : Step X A J | Bare N (P.allowed N B Z) r}, ⋃ l ∈ (↑N : Set X),
    ⋃ F ∈ FiniteParts (Iio l), ⋃ z ∈ L.pick r l F, ⋃ x ∈ (↑z.1.nodes : Set X), P.node x

structure SmallSupport (P : Stage X A J a b hc K) (N : Finset X) : Prop where
  bot : (P.node ⊥).Countable
  body : ∀ x ∈ N, (P.body x).Countable
  pred : ∀ x ∈ N, (Iio x).Countable

variable {N : Finset X} {B : Finset A} {L : Selector P.frame D}

theorem outputs_count (hs : P.SmallSupport N) {Z : Set c.ToType} (hz : Z.Countable) :
    (P.outputs L N B Z).Countable := by
  have ha : (P.allowed N B Z).Countable :=
    (B.countable_toSet.union (N.countable_toSet.biUnion hs.body)).union (hz.image _)
  apply (bare_count N ha).biUnion
  intro r _
  apply N.countable_toSet.biUnion
  intro l hl
  apply (parts_count (hs.pred l hl)).biUnion
  intro F _
  apply (L.count r l F).biUnion
  intro z _
  apply z.1.nodes.countable_toSet.biUnion
  intro x _
  by_cases h : x = ⊥
  · exact h.symm ▸ hs.bot
  · exact P.count x h

theorem capture_finite {Ω : Type} {R : ℕ → Set Ω} (hr : Monotone R)
    {s : Set Ω} (hs : s.Finite) (h : ∀ x ∈ s, ∃ n, x ∈ R n) : ∃ n, s ⊆ R n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i,hi⟩ := h a (mem_insert _ _)
    obtain ⟨j,hj⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    exact ⟨max i j,insert_subset (hr (le_max_left _ _) hi)
      (hj.trans (hr (le_max_right _ _)))⟩

theorem outputs_limit {Z : ℕ → Set c.ToType} (hz : Monotone Z)
    (h : ∀ n, P.outputs L N B (Z n) ⊆ Z (n+1)) :
    P.outputs L N B (⋃ i, Z i) ⊆ ⋃ i, Z i := by
  intro x hx
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp hx
  let R (n : ℕ) := P.allowed N B (Z n)
  have mono : Monotone R := fun _ _ hij =>
    union_subset_union Subset.rfl (image_mono (hz hij))
  have fin := N.finite_toSet.biUnion (fun y _ => (r.dec y).finite_toSet)
  have cap : ∀ y ∈ (⋃ i ∈ (↑N : Set X), (↑(r.dec i) : Set A)), ∃ n, y ∈ R n := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    rcases hr.decor i hi hy with h'|⟨z,hz,rfl⟩
    · exact ⟨0,Or.inl h'⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨n,Or.inr ⟨z,hn,rfl⟩⟩
  obtain ⟨n,hn⟩ := capture_finite mono fin cap
  have hr' : Bare N (R n) r :=
    ⟨hr.nodes,hr.tests,hr.outside,fun i hi _ hy => hn (mem_biUnion hi hy)⟩
  exact mem_iUnion.mpr ⟨n+1,h n (mem_iUnion₂.mpr ⟨r,hr',hx⟩)⟩

def family (P : Stage X A J a b hc K) (L : Selector P.frame D)
    (N : Finset X) (B : Finset A) : Set (Set c.ToType) :=
  {Z | InitialMu Z ∧ P.outputs L N B Z ⊆ Z}

private theorem enlarge (hs : P.SmallSupport N) (L : Selector P.frame D) (B : Finset A)
    (Z : {Z : Set c.ToType // Z.Countable}) :
    ∃ U : {Z : Set c.ToType // Z.Countable}, Z.val ⊆ U.val ∧
      P.outputs L N B Z.val ⊆ U.val ∧
      ∀ i ∈ up hc.le ⁻¹' Z.val, ∀ j < i, up hc.le j ∈ U.val := by
  obtain ⟨δ,hδ⟩ := Reading.bound (Z.property.preimage (up_mono hc.le).injective)
  let U := Z.val ∪ P.outputs L N B Z.val ∪ up hc.le '' Iio δ
  have hu : U.Countable := (Z.property.union (outputs_count hs Z.property)).union
    ((Branches.initial_countable δ).image _)
  exact ⟨⟨U,hu⟩,subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left,
    fun i hi j hj => Or.inr ⟨j,hj.trans (hδ i hi),rfl⟩⟩

theorem family_unbounded (hs : P.SmallSupport N) (L : Selector P.frame D) (B : Finset A) :
    Unbounded (P.family L N B) := by
  intro s h
  choose f hf using enlarge hs L B
  let Z (n : ℕ) := (f^[n] ⟨s,h⟩).val
  have step (n : ℕ) : Z n ⊆ Z (n+1) ∧ P.outputs L N B (Z n) ⊆ Z (n+1) ∧
      ∀ i ∈ up hc.le ⁻¹' Z n, ∀ j < i, up hc.le j ∈ Z (n+1) := by
    simp only [Z,Function.iterate_succ_apply']
    exact hf _
  let T := ⋃ n, Z n
  have ht : T.Countable := countable_iUnion fun n => (f^[n] ⟨s,h⟩).property
  have mono : Monotone Z := monotone_nat_of_le_succ fun n => (step n).1
  have incl : s ⊆ T := subset_iUnion Z 0
  let R := up hc.le ⁻¹' T
  obtain ⟨δ,hδ⟩ := Reading.bound (ht.preimage (up_mono hc.le).injective)
  have ne : Rᶜ.Nonempty := ⟨δ,fun h => (lt_irrefl _) (hδ δ h)⟩
  obtain ⟨ν,hν,hl⟩ := wellFounded_lt.has_min Rᶜ ne
  have eq : R = Iio ν := by
    ext i
    constructor
    · intro hi
      change up hc.le i ∈ ⋃ n, Z n at hi
      obtain ⟨n,hn⟩ := mem_iUnion.mp hi
      rcases lt_trichotomy i ν with h|rfl|h
      · exact h
      · exact (hν (mem_iUnion.mpr ⟨n,hn⟩)).elim
      · exact (hν (mem_iUnion.mpr ⟨n+1,(step n).2.2 i hn ν h⟩)).elim
    · intro hi
      by_contra hn
      exact hl i hn hi
  exact ⟨T,⟨(mu_eq hc.le eq).1,outputs_limit mono (fun n => (step n).2.1)⟩,ht,incl⟩

/-- A countable-valued function fixed using the selector and the finite
old data, independently of m and the labels. This is the only game closure
needed from the upper elementary model. -/
theorem region_function (cuts : Cuts a b c) (P : Stage X A J a b hc K)
    (L : Selector P.frame D) (N : Finset X) (B : Finset A) :
    ∃ f : Finset c.ToType → Set c.ToType, (∀ t, (f t).Countable) ∧
      ∀ Y, InitialMu Y → FClosed f Y → P.SmallSupport N →
      ∀ (ι : Type) [Finite ι] (T : ι → LadderTable), Cuts.Ladders a b Y T →
      ∀ u : ℕ → Bool, ∃ W ⊆ Y, P.outputs L N B W ⊆ W ∧
        ∀ i, PairOK (T i) a b W Y ∧ Pass (T i) a b hc W Y u := by
  by_cases hs : P.SmallSupport N
  · obtain ⟨F,f,hf,good⟩ := cuts.oscillation (family_unbounded hs L B)
      (fun _ h => h.1)
    refine ⟨f,hf,?_⟩
    intro Y hy hc _ ι _ T hl u
    obtain ⟨t,_,ht,ho⟩ := good _ hy hc ι T hl u
    exact ⟨F.pick t,ht,(F.mem t).2,ho⟩
  · exact ⟨fun _ => ∅,fun _ => countable_empty,fun _ _ _ h => (hs h).elim⟩

def regionOp (cuts : Cuts a b c) (P : Stage X A J a b hc K)
    (L : Selector P.frame D) (N : Finset X) (B : Finset A) :=
  (region_function cuts P L N B).choose

theorem regionOp_count (cuts : Cuts a b c) (t : Finset c.ToType) :
    (regionOp cuts P L N B t).Countable :=
  (region_function cuts P L N B).choose_spec.1 t

/-- Elementary-model hypotheses. The operator in the fourth field was
fixed independently of the upper model. The final field uses only internal
test-free conditions and the countable selections for internal patterns. -/
structure ClosedModel (cuts : Cuts a b c) (P : Stage X A J a b hc K)
    (L : Selector P.frame D) (m : X) (accept : Step X A J → S → Prop) : Prop where
  bot : (P.node ⊥).Countable
  bodies : ∀ x < m, (P.body x).Countable
  predecessors : ∀ x < m, (Iio x).Countable
  game : ∀ N : Finset X, (∀ x ∈ N, x < m) → ∀ B : Finset A, ↑B ⊆ P.body m →
    FClosed (regionOp cuts P L N B) (P.node m)
  selector : ∀ N : Finset X, (∀ x ∈ N, x < m) →
    ∀ r : Step X A J, Bare N (P.body m) r → ∀ l ∈ N, ∀ F : Finset X, ↑F ⊆ Iio l →
    ∀ v u, (v,u) ∈ L.pick r l F →
      (∀ x ∈ v.nodes, x < m) ∧
      (∀ x ∈ v.nodes, ↑(v.dec x) ⊆ P.body m) ∧ accept v u

variable {cuts : Cuts a b c} {accept : Step X A J → S → Prop}

/-- Discharge the regions premise of the successor master theorem. -/
theorem ClosedModel.regions (M : P.ClosedModel cuts L m accept)
    (h : Master P.frame q m) (lad : Cuts.Ladders a b (P.node m) P.label)
    (b₀ : Finset A) (hb : ↑b₀ ⊆ P.body m) :
    ∃ W, TopRegion P q m W ∧
      ∀ g : X → Finset A, (∀ p ∈ q.nodes, p < m → ↑(g p) ⊆ P.GuardDomain q m b₀ W) →
        ∀ l ∈ q.nodes, l < m →
          ClosedAt L (trim q m g false) l m (fun y => P.node y ⊆ W) accept := by
  let N := q.nodes.filter (· < m)
  let B := b₀ ∪ N.biUnion q.dec
  have lower (x : X) (hx : x ∈ N) : x < m := (Finset.mem_filter.mp hx).2
  have sub : ↑B ⊆ P.body m := by
    unfold B
    rw [Finset.coe_union,Finset.coe_biUnion]
    refine union_subset hb (iUnion₂_subset ?_)
    exact fun x hx => h.contain x (Finset.mem_filter.mp hx).1 m h.mem (lower x hx)
  have hs : P.SmallSupport N :=
    ⟨M.bot,fun x hx => M.bodies x (lower x hx),fun x hx => M.predecessors x (lower x hx)⟩
  let T (i : q.tests m) := P.label i.val.1
  have hl : Cuts.Ladders a b (P.node m) T :=
    ⟨fun i => lad.mu i.val.1,fun i => lad.a i.val.1,fun i => lad.b i.val.1,
      fun i => lad.c i.val.1⟩
  obtain ⟨W,hw,closed,ok⟩ := (region_function cuts P L N B).choose_spec.2
    (P.node m) (P.initial m h.actual) (M.game N lower B sub) hs _ T hl (P.target m)
  refine ⟨W,⟨hw,fun t ht => (ok ⟨t,ht⟩).1,fun t ht => (ok ⟨t,ht⟩).2⟩,?_⟩
  intro g hg l hq hl F hf v u hv
  have hl' : l ∈ N := Finset.mem_filter.mpr ⟨hq,hl⟩
  have hf' : ↑F ⊆ Iio l := fun z hz => hf z hz
  have allowedSub : P.allowed N B W ⊆ P.body m := by
    refine union_subset (union_subset sub (iUnion₂_subset
      (fun x hx => P.mono (lower x hx).le))) ?_
    rintro _ ⟨i,hi,rfl⟩
    exact (P.proj m i).mp (hw hi)
  have dom : P.GuardDomain q m b₀ W ⊆ P.allowed N B W := by
    rintro y ((hy|hy)|hy)
    · exact Or.inl (Or.inl (Finset.mem_union.mpr (Or.inl hy)))
    · obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
      obtain ⟨hxm,hy⟩ := mem_iUnion.mp hy
      exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxm⟩,hy⟩))
    · exact Or.inr hy
  let r := trim q m g false
  have hr : Bare N (P.allowed N B W) r := by
    refine ⟨rfl,fun _ => by simp [r,trim],?_,?_⟩
    · intro x hx
      simp only [N,Finset.mem_filter] at hx
      simp [r,trim,hx]
    intro x hx
    have hm := Finset.mem_filter.mp hx
    simp only [r,trim,ite_eq_left hm,Finset.coe_union]
    apply union_subset _ ((hg x hm.1 hm.2).trans dom)
    intro y hy
    exact Or.inl (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩))))
  have hr' : Bare N (P.body m) r := ⟨hr.nodes,hr.tests,hr.outside,
    fun x hx => (hr.decor x hx).trans allowedSub⟩
  obtain ⟨small,decor,acc⟩ := M.selector N lower r hr' l hl' F hf' v u hv
  refine ⟨⟨small,?_,decor⟩,acc⟩
  intro x hx y hy
  apply closed
  exact mem_iUnion₂.mpr ⟨r,hr,mem_iUnion₂.mpr ⟨l,hl',mem_iUnion₂.mpr
    ⟨F,hf',mem_iUnion₂.mpr ⟨(v,u),hv,mem_iUnion₂.mpr ⟨x,hx,hy⟩⟩⟩⟩⟩

theorem ClosedModel.master (M : P.ClosedModel cuts L m accept) (h : Master P.frame q m)
    (lad : Cuts.Ladders a b (P.node m) P.label) (d : DensePairs P.frame D) (s : S) :
    ∃ v u, D v u ∧ accept v u ∧ Continuum.Compatible s u ∧
      ∃ r, Valid P.frame r ∧ Ext r q ∧ Ext r v :=
  Stage.master h L d (M.regions h lad) s

end
end Moore.Successor.Stage
