import PaperII.HighSecondReading

/-! # The full master induction on the high side -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

namespace Page
open Layout Moore.Game.Forced
variable (A : P.Page i)

theorem along_evaluation (p : Cond _ A.R) {J : Set A.J} (cj : J.Countable)
    {s : Set O} (cs : s.Countable) :
    Along p fun G => ∃ E : A.J → LadderTable, (∀ j, GoodLadder (E j)) ∧
      ∀ j ∈ J, Log.TableMatches G (E j)
        (decisions (Iteration.Label.trimmed s ladder_exists.choose (A.b.catalog j))) := by
  have single := fun (j : A.J) (_ : j ∈ J) =>
    Iteration.Label.along_ladder p cs ladder_exists.choose_spec j.property
  apply (Along.each cj single).mono
  intro G _ h
  have each (j : A.J) : ∃ E, GoodLadder E ∧ (j ∈ J → Log.TableMatches G E
      (decisions (Iteration.Label.trimmed s ladder_exists.choose (A.b.catalog j)))) := by
    by_cases m : j ∈ J
    · obtain ⟨E,g,a⟩ := h j m
      exact ⟨E,g,fun _ => a⟩
    exact ⟨_,ladder_exists.choose_spec,fun b => (m b).elim⟩
  choose E good matches' using each
  exact ⟨E,good,matches'⟩

theorem setup : Setup A.chart A.R where
  nil := by
    change (grid i).level.elem ⁻¹' (grid i).body ⊥ = ∅
    rw [(grid i).bot,preimage_empty]
  stamp := (grid i).stamp_eq
  along := by
    intro p q
    let U := grid i
    let J := ⋃ y ∈ (q.nodes : Set U.X), Prod.fst '' (q.tests y : Set (A.J × Moore.Reading.I))
    have count : J.Countable := q.nodes.finite_toSet.countable.biUnion
      fun y _ => (q.tests y).finite_toSet.countable.image _
    let Y₀ : Set (Set Object) := U.body '' q.nodes
    have cy : Y₀.Countable := q.nodes.finite_toSet.countable.image _
    let rows := ⋃ y ∈ Y₀, Iteration.Label.rows (cuts i).a (cuts i).b (point i y)
    have small : rows.Countable := cy.biUnion fun _ _ => (Iteration.Label.rows_finite ..).countable
    let d := q.nodes.image fun y => frame.height (U.body y)
    apply ((A.along_words p d).and (A.along_evaluation p count small)).mono
    rintro G dir ⟨⟨K,t,ok,w⟩,E,good,eval⟩
    refine ⟨E,K,fun y => t (frame.height (U.body y)),
      fun j x h => Layout.presents ok (U.known h) (E j),?_,?_,?_⟩
    · intro y my ny k mk x nx lt
      have m : k.1 ∈ J := mem_iUnion₂.mpr ⟨y,my,mem_image_of_mem Prod.fst mk⟩
      obtain ⟨r,mr,u⟩ := w _ (Finset.mem_image_of_mem (fun y => frame.height (U.body y)) my)
      have sub : Iteration.Label.rows (cuts i).a (cuts i).b (point i (U.body y)) ⊆ rows :=
        fun _ h => mem_iUnion₂.mpr ⟨U.body y,mem_image_of_mem _ my,h⟩
      exact A.read_word dir.dir mr u k.1 (eval _ m) sub
        ((data blankTable words).node_count i (U.facts.small _ (U.known ny)))
        (U.facts.pair _ (U.known nx) _ (U.known ny) ((U.below nx ny).mp lt) _ (good _))
    · intro j x y nx lt
      have ny := ne_bot_of_gt lt
      exact U.facts.pair _ (U.known nx) _ (U.known ny) ((U.below nx ny).mp lt) _ (good j)
    exact fun m nm => Layout.ladders (U.known nm) good

end Page

variable (P)
theorem models :
    ∀ i, 1 ≤ i → i ≤ θ.ord → Base P.geom i ∧
      ∀ R : Presentation P.F i, Unused P.beginStep.diagrams Mark.link clock R := by
  apply P.beginStep.induction P.closed
  intro i pos hi base unused
  obtain ⟨R,b,e,_⟩ := P.obtainManual hi pos False False.elim
  let A : Page P i := ⟨pos,R,b,e⟩
  have sm : (a i) ≤ Order.cof (cuts i).a.ToType := by
    change a i ≤ Order.cof (a i).ord.ToType
    rw [Ordinal.cof_toType,(regular_a i).cof_ord]
  exact A.letter.advances (unused _) base A.chart A.setup (game i)
    (R.chain (P.chain.1 i hi)) sm

theorem full (hi : i < θ.ord) (pos : 1 ≤ i) :
    ∃ A : P.Page i, A.b.Full := by
  obtain ⟨R,b,e,h⟩ := P.obtainManual hi pos True (fun _ => (P.models _ pos hi.le).1)
  exact ⟨⟨pos,R,b,e⟩,h trivial⟩

theorem topModel : Base P.geom θ.ord :=
  (P.models _ (by simpa using Order.succ_le_of_lt P.pos) le_rfl).1

end Program
end
end PaperII.HighSecond
