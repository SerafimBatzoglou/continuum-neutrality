import Moore.SignalAlong
import Moore.Site

/-!
# A local catalogue for the external tests

Fix the labels and upper nodes in advance. A countable family of
dense requests suffices to obtain the correct positive-signal test
for every legal lower node. Neither the lower nodes nor the set of
all legal nodes need be countable.
-/

namespace Moore.Coding.Data.Catalogue
open Iteration Traces Ordinal Cardinal Set Reading Game.Forced
open scoped Classical
noncomputable section
universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}
  {M : Data A T θ τ} {i : O} {D : Record τ A}
  {R : Presentation (M.base.language D) i}
  {G : Set (Cond _ R)} {s Y : Set (Set A)} {J : Set (Labels τ)}

def requests (M : Data A T θ τ) (i : O) (Y : Set (Set A)) : Set O :=
  ⋃ y ∈ Y, Label.rows (M.cuts i).a (M.cuts i).b (M.node i y)

theorem count_requests (M : Data A T θ τ) (i : O) (h : Y.Countable) :
    (requests M i Y).Countable := h.biUnion fun _ _ => (Label.rows_finite ..).countable

def ReadsAt (R : Presentation (M.base.language D) i) (G : Set (Cond _ R))
    (j : Labels τ) (E : LadderTable) (x y : Set A) : Prop :=
  (M.base.language D).read (Order.succ i) (imageOf M.base R G) j y x ↔
    Pass E (M.cuts i).a (M.cuts i).b (M.cuts i).hc
      (M.node i x) (M.node i y) (M.target (M.frame.height y))

variable (C : Catalogue R)
include C

theorem one_label (p : Cond _ R) (cy : Y.Countable) (j : Labels τ)
    (named : (M.base.language D).named (Order.succ i) j) :
    Along p fun G => ∃ E, GoodLadder E ∧
      ∀ y ∈ Y, y.Countable → ∀ x, PairOK E (M.cuts i).a (M.cuts i).b
        (M.node i x) (M.node i y) → ReadsAt R G j E x y := by
  change (D (Order.succ i)).named j at named
  rw [C.named] at named
  rcases j with j|j
  · change Ladder (C.entries j) at named
    obtain ⟨d,gd⟩ := ladder_exists
    apply (Label.along_ladder p (count_requests M i cy) gd named).mono
    rintro G a ⟨E,good,ev⟩
    refine ⟨E,good,?_⟩
    intro y my cnt x pair
    change M.base.Positive (Order.succ i) (imageOf M.base R G)
      ((D (Order.succ i)).test (.inl j) y x) ↔ _
    rw [C.test]
    exact Label.read_rows M.base R a.dir ev
      (fun _ m => mem_iUnion₂.mpr ⟨y,my,m⟩) (M.cuts i).hc (M.node_count i cnt) pair _
  exact False.elim named

theorem along_signals (p : Cond _ R) (cj : J.Countable) (cy : Y.Countable) :
    Along p fun G => ∃ E : Labels τ → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ j ∈ J, (M.base.language D).named (Order.succ i) j →
        ∀ y ∈ Y, y.Countable → ∀ x, PairOK (E j) (M.cuts i).a (M.cuts i).b
          (M.node i x) (M.node i y) → ReadsAt R G j (E j) x y := by
  let U := {j ∈ J | (M.base.language D).named (Order.succ i) j}
  have cnt : U.Countable := cj.mono fun _ h => h.1
  apply (Along.each cnt (fun j m => C.one_label p cy j m.2)).mono
  intro G _ hit
  have each (j : Labels τ) : ∃ E, GoodLadder E ∧
      (j ∈ U → ∀ y ∈ Y, y.Countable → ∀ x, PairOK E (M.cuts i).a (M.cuts i).b
        (M.node i x) (M.node i y) → ReadsAt R G j E x y) := by
    by_cases m : j ∈ U
    · obtain ⟨E,g,t⟩ := hit j m
      exact ⟨E,g,fun _ => t⟩
    obtain ⟨d,gd⟩ := ladder_exists
    exact ⟨d,gd,fun k => (m k).elim⟩
  choose E good eq using each
  exact ⟨E,good,fun j m n => eq j ⟨m,n⟩⟩

theorem along_evaluation (p : Cond _ R) (facts : Facts M i s)
    (cj : J.Countable) (cy : Y.Countable) :
    Along p fun G => ∃ E : Labels τ → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ j ∈ J, (M.base.language D).named (Order.succ i) j →
        ∀ y ∈ Y, y ∈ s → ∀ x ∈ s, M.frame.Below (Order.succ i) x y →
          ReadsAt R G j (E j) x y := by
  apply (C.along_signals p cj cy).mono
  rintro G _ ⟨E,g,eq⟩
  exact ⟨E,g,fun j m n y hy my x mx lt =>
    eq j m n y hy (facts.small _ my) x (facts.pair x mx y my lt _ (g j))⟩

theorem along_site (p : Cond _ R) (facts : Facts M i s)
    {K : Set C.J} (ck : K.Countable) (cy : Y.Countable) :
    Along p fun G => ∃ E : C.J → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ j ∈ K, ∀ y ∈ Y, y ∈ s → ∀ x ∈ s, M.frame.Below (Order.succ i) x y →
        ReadsAt R G (.inl j.val) (E j) x y := by
  let key : C.J → Labels τ := fun j => .inl j.val
  apply (C.along_evaluation p facts (ck.image key) cy).mono
  rintro G _ ⟨E,g,eq⟩
  refine ⟨E ∘ key,fun _ => g _,fun j m => eq _ (mem_image_of_mem key m) ?_⟩
  change (D (Order.succ i)).named (.inl j.val)
  rw [C.named]
  exact j.property

theorem along_tests (p : Cond _ R) (facts : Facts M i s)
    {tests : Set (Set A × O × Labels τ)} (cnt : tests.Countable)
    (named : ∀ y z j, (y,z,j) ∈ tests → (M.base.language D).named (Order.succ i) j) :
    Along p fun G => ∃ E : Labels τ → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ y z j, (y,z,j) ∈ tests → y ∈ s → ∀ x ∈ s,
        M.frame.Below (Order.succ i) x y → ReadsAt R G j (E j) x y := by
  apply (C.along_evaluation p facts (cnt.image fun t => t.2.2) (cnt.image Prod.fst)).mono
  rintro G _ ⟨E,g,eq⟩
  exact ⟨E,g,fun y z j h => eq _ (mem_image_of_mem _ h) (named y z j h) y (mem_image_of_mem _ h)⟩

theorem along_plan (p : Cond _ R) (facts : Facts M i s)
    {α : O} {q : Plan A (Labels τ)} (good : Good (M.base.language D) α q) :
    Along p fun G => ∃ E : Labels τ → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ y z j, (y,z,j) ∈ (q.data (Order.succ i)).tests → y ∈ s → ∀ x ∈ s,
        M.frame.Below (Order.succ i) x y → ReadsAt R G j (E j) x y :=
  C.along_tests p facts (q.data _).finiteTests.countable (good.typed _).2

end
end Moore.Coding.Data.Catalogue
