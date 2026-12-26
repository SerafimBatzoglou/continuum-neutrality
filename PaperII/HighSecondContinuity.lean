import PaperII.HighSecondRelease

/-! # Continuity of the enriched filtration

As in Neutral.LocalRows, a decoration controls the trace below the
upper node. A predecessor must first be enriched before its index can
be queried in the actual sequence.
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

include hi

theorem gap (a : D.occurs p y) :
    ∃ o : Option (Set Object),
      (∀ x, o = some x → x ∈ frame.nodes p.plan.gens J ∧ frame.Below J x y.val) ∧
      ∀ x ∈ frame.nodes p.plan.gens J, frame.earlier J o x → x = y.val ∨
        frame.Below J y.val x := by
  have chain := p.good.chain J (Order.succ_le_of_lt hi)
  let s := {x | x ∈ frame.nodes p.plan.gens J ∧ frame.Below J x y.val}
  by_cases e : s.Nonempty
  · have finite : s.Finite := by
      apply ((p.plan.gens.finite_toSet).image (fun g => frame.proj g.body J)).subset
      rintro x ⟨⟨g,m,_,rfl⟩,_⟩
      exact ⟨g,m,rfl⟩
    obtain ⟨z,hz,high⟩ := finite.exists_maximalFor frame.height s e
    refine ⟨some z,fun x eq => Option.some.inj eq ▸ hz,?_⟩
    intro x hx earlier
    rcases chain hx a.1 with rfl|u|u
    · exact Or.inl rfl
    · have l : frame.Below J z x := earlier
      exact (l.1.not_ge (high ⟨hx,u⟩ l.1.le)).elim
    exact Or.inr u
  refine ⟨none,by simp,?_⟩
  intro x hx _
  rcases chain hx a.1 with u|u|u
  · exact Or.inl u
  · exact (e ⟨x,hx,u⟩).elim
  exact Or.inr u

theorem decoration (a : D.occurs p y) (z : Object) (m : z ∈ y.val) :
    ∃ q ≤ p, ∃ o : Option (Set Object),
      (o,z) ∈ (q.plan.data J).dec ∧
      ∀ x, o = some x → x ∈ frame.nodes p.plan.gens J ∧ frame.Below J x y.val := by
  obtain ⟨o,mem,h⟩ := D.gap hi a
  let old := p.plan.data J
  let e : Entry Object (Label θ κ Y) :=
    {old with dec := insert (o,z) old.dec,finiteDec := old.finiteDec.insert _}
  have ha : J ≤ θ.ord := Order.succ_le_of_lt hi
  suffices ∃ q ≤ p, q.plan.data J = e ∧ q.plan.gens = p.plan.gens by
    obtain ⟨q,k,b,_⟩ := this
    exact ⟨q,k,o,by rw [b]; exact mem_insert _ _,mem⟩
  refine changeEntry p ha e ⟨?_,(p.good.typed J).2⟩
    ⟨subset_insert _ _,Subset.rfl⟩ ?_
  · intro x v u
    rcases mem_insert_iff.mp u with eq|u
    · have := (facts i).level _ y.property m
      rwa [(Prod.mk.inj eq).2]
    exact (p.good.typed J).1 x v u
  intro w hw
  obtain ⟨d,k⟩ := p.good.valid J ha w hw
  refine ⟨⟨d,k.chain,e.finiteDec,k.finite_tests,?_,?_,k.tested,k.passes⟩,le_rfl⟩
  · intro x v u
    rcases mem_insert_iff.mp u with eq|u
    · exact (mem _ (Prod.mk.inj eq).1.symm).1
    exact k.anchored u
  · intro x v u g hg above
    rcases mem_insert_iff.mp u with eq|u
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases h _ hg above with rfl|lt
      · exact m
      exact lt.2.2.1 m
    exact k.decor u hg above

theorem continuity {δ : Level} (lim : Reading.Limit δ) (sel : (D.sequence hi).pick δ p y)
    (z : (cuts i).c.ToType) (mem : z ∈ point i y.val) :
    ∃ q ≤ p, ∃ j < δ, ∃ x, (D.sequence hi).pick j q x ∧ z ∈ point i x.val := by
  let C := D.sequence hi
  obtain ⟨q,k,o,d,f⟩ := D.decoration hi (C.seen sel) (frame.obj z.toOrd.val) mem
  have step : ∃ r ≤ q, ∃ i < δ, ∃ x, C.pick i r x ∧ frame.earlier J o x.val := by
    cases o with
    | none =>
      obtain ⟨i,hi⟩ := lim.1
      obtain ⟨r,l,x,a⟩ := C.total i q
      exact ⟨r,l,i,hi,x,a,trivial⟩
    | some b =>
      obtain ⟨m,lt⟩ := f _ rfl
      obtain ⟨v,hv,u,uv,eb⟩ := D.enrich q ((k J (Order.succ_le_of_lt hi)).1 m) hi
      obtain ⟨r,l,i,a⟩ := C.indexed uv
      have id := C.lt a (C.lower (l.trans (hv.trans k)) sel)
        (lt_iff.mpr (by rw [eb]; exact lt.1))
      obtain ⟨j,ij,jd⟩ := lim.2 i id
      obtain ⟨s,h,x,w⟩ := C.total j r
      have less := D.below hi (C.lower h a) w ij
      rw [eb] at less
      exact ⟨s,h.trans (l.trans hv),j,jd,x,w,less⟩
  obtain ⟨r,l,i,id,x,w,v⟩ := step
  have ha : J ≤ θ.ord := Order.succ_le_of_lt hi
  have e := (l J ha).2.1.1 d
  have valid := (r.good.valid J ha {r.plan} ((basis θ κ Y).sat_self _ _)).2
  exact ⟨r,l.trans k,i,id,x,w,valid.decor e (C.seen w).1 v⟩


end Release
end Program
end
end PaperII.HighSecond
