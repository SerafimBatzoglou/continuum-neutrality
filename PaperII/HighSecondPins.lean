import PaperII.HighSecondContinuity

/-! # Tests and local certificates for the enriched sequence

The test insertion is adapted from Neutral.LocalPins. Each witness now
also asserts a word decision in the preparation. The reader identifies
that word with the one recorded by the selected upper node.
-/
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

open Page
open Continuum (Value)
variable {T : Presentation P.F θ.ord}

open Moore.PsiBool (lv lev lv_lev lv_ord lv_lt grd Sequence SoundMark ProperPair changeEntry)
open Ordinal

namespace Release
open Layout
variable (D : Release T) (hi : i < θ.ord) {x y : Carrier i} {p q : Cond _ T}
local notation "J" => Order.succ i

open Continuum.BooleanTest (pull)
variable (A : Page P i) (π : Restriction T A.R) (l : Index κ)
abbrev projected (a : Addresses) := pull π.map (A.b.catalog l a)

include hi


theorem bound (a : D.occurs p y) :
    ∃ t < frame.height y.val, ∀ x ∈ frame.nodes p.plan.gens J,
      frame.Below J x y.val → frame.height x ≤ t := by
  obtain ⟨o,m,g⟩ := D.gap hi a
  cases o with
  | none =>
    refine ⟨0,((facts i).limit _ y.property).pos,?_⟩
    intro x h e
    rcases g _ h trivial with rfl|u
    · exact (lt_irrefl _ e.1).elim
    exact (u.1.asymm e.1).elim
  | some b =>
    obtain ⟨hb,lt⟩ := m _ rfl
    refine ⟨_,lt.1,?_⟩
    intro x h e
    by_contra! bad
    rcases p.good.chain J (Order.succ_le_of_lt hi) hb h with rfl|u|u
    · exact lt_irrefl _ bad
    · rcases g _ h u with rfl|v
      · exact lt_irrefl _ e.1
      exact v.1.asymm e.1
    exact bad.asymm u.1

theorem test (h : Ladder (A.b.catalog l)) (a : D.occurs p y) :
    ∃ q ≤ p, ∃ t < frame.height y.val, (y.val,t,.inl l) ∈ (q.plan.data J).tests := by
  obtain ⟨t,ht,small⟩ := D.bound hi a
  let old := p.plan.data J
  let e : Entry Object (Label θ κ Y) :=
    {old with tests := insert (y.val,t,.inl l) old.tests,finiteTests := old.finiteTests.insert _}
  have ha : J ≤ θ.ord := Order.succ_le_of_lt hi
  suffices ∃ q ≤ p, q.plan.data J = e ∧ q.plan.gens = p.plan.gens by
    obtain ⟨q,k,b,_⟩ := this
    exact ⟨q,k,t,ht,by rw [b]; exact mem_insert _ _⟩
  refine changeEntry p ha e ⟨(p.good.typed J).1,?_⟩
    ⟨Subset.rfl,subset_insert _ _⟩ ?_
  · intro x _ c m
    rcases mem_insert_iff.mp m with eq|m
    · rw [(Prod.mk.inj (Prod.mk.inj eq).2).2]
      change (P.M J).named (.inl l)
      rw [A.eq]
      exact h
    exact (p.good.typed J).2 x _ c m
  intro w hw
  obtain ⟨d,k⟩ := p.good.valid J ha w hw
  refine ⟨⟨d,k.chain,k.finite_dec,e.finiteTests.image _,k.anchored,k.decor,?_,?_⟩,le_rfl⟩
  · rintro x i R ⟨g,u,eq⟩
    rcases mem_insert_iff.mp u with rfl|v
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨a.1,ht⟩
    exact k.tested ⟨_,v,eq⟩
  · rintro x i R ⟨g,u,eq⟩ b hb less lt
    rcases mem_insert_iff.mp u with rfl|v
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ((small b hb less).not_gt lt).elim
    exact k.passes ⟨_,v,eq⟩ hb less lt

omit hi in
theorem sound_mark {r : Lot θ κ Y}
    (e : (basis θ κ Y).before J p.plan r) :
    SoundMark (projected A π l) p (marks (basis θ κ Y) A.R (A.b.catalog l) r) := by
  rintro d hd _ n b ⟨x,y,hx,hy,q,le,t⟩
  have eq := (PsiBool.point_eq x (PsiBool.index hd)).mp (hx.trans (PsiBool.point_index _).symm)
  subst x
  have k := ((basis θ κ Y).through P.M _ _ _).mp (π.down p)
  have sq : π.map.proj p ≤ q :=
    ((basis θ κ Y).through P.M _ _ _).mpr ((basis θ κ Y).trans k ((basis θ κ Y).trans e le))
  exact ⟨y,hy,(A.b.catalog l _).down sq t⟩

theorem pair {t : O} (d : (y.val,t,.inl l) ∈ (p.plan.data J).tests)
    (my : D.occurs p y) (a : D.occurs p x) (lt : frame.Below J x.val y.val) (b : t < frame.height x.val) :
    ProperPair (cuts i).a (cuts i).b (cuts i).hc
      (point i x.val) (point i y.val) y.word
      (projected A π l) p := by
  obtain ⟨C,hC⟩ := Moore.ladder_exists
  have ok := (facts i).pair _ x.property _ y.property lt C hC
  refine ⟨ladder_limit ok.firstL,ladder_limit ok.secondL,ladder_limit ok.thirdL,?_⟩
  have ha : J ≤ θ.ord := Order.succ_le_of_lt hi
  have v := (p.good.valid J ha {p.plan} ((basis θ κ Y).sat_self _ _)).2
  have yes := v.passes (z := y.val) (t := t)
    (P := P.F.read J {p.plan} (.inl l) y.val) ⟨_,d,rfl⟩ a.1 lt b
  change (basis θ κ Y).Positive J {p.plan}
    ((P.M J).test (.inl l) y.val x.val) at yes
  obtain ⟨r,⟨s,hs,e⟩,m⟩ := yes
  obtain rfl := mem_singleton_iff.mp hs
  rw [A.eq] at m
  obtain ⟨u,w,yes⟩ := m
  obtain ⟨_,_,_,unique⟩ := P.reader.sound (start p.plan).aux
  have a := P.reader.lower (start_mono A.pos e).1 w
  have eq := (unique _ _ a).trans (unique _ _ my.2.1).symm
  subst u
  exact ⟨_,sound_mark A π l e,yes⟩

theorem tail (h : Ladder (A.b.catalog l)) {δ : Level} (lim : Reading.Limit δ)
    (sel : (D.sequence hi).pick δ p y) :
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ j < δ, t < j → ∀ x, (D.sequence hi).pick j r x →
      ProperPair (cuts i).a (cuts i).b (cuts i).hc
        (point i x.val) (point i y.val) y.word
        (projected A π l) r := by
  let S := D.sequence hi
  obtain ⟨q,k,b,hb,tested⟩ := D.test hi A l h (S.seen sel)
  have low : b < ω₁ := hb.trans ((facts i).height _ y.property)
  have e : lev b < ht y := (lv_ord ..).mp (by rw [lv_lev low,height]; exact hb)
  obtain ⟨r,m,t,td,u,g,mem⟩ := D.continuity hi lim (S.lower k sel) (embedCut (cuts i).hc (lev b))
    ((stamp_iff _ _).mpr e)
  refine ⟨r,m.trans k,t,td,?_⟩
  intro v w i id ti x f
  have h' := (lv_ord ..).mpr ((stamp_iff u _).mp mem)
  rw [lv_lev low,height] at h'
  have lt := lt_iff.mp (S.inc (S.lower w g) f ti)
  have ha : J ≤ θ.ord := Order.succ_le_of_lt hi
  have eq : (y.val,b,.inl l) ∈ (v.plan.data J).tests := ((w.trans m) J ha).2.1.2 tested
  exact D.pair hi A π l eq (S.seen (S.lower (w.trans (m.trans k)) sel)) (S.seen f) (D.below hi f (S.lower (w.trans (m.trans k)) sel) id)
    (h'.trans lt)


end Release
end Program
end
end PaperII.HighSecond
