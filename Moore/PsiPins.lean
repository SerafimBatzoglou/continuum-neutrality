import Moore.PsiRows

/-!
# Dense requests for the finite oscillation tests

A new test can be placed above all current predecessors of the upper
row. Continuity makes it active on a whole tail. Each decision used by
a pinned comparison is inherited by the final condition.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Cardinal Set Moore.Reading Moore.Iteration
open Continuum (Index)
open Moore.Coding.Data.Bounds (PlanData)
open Continuum.BooleanTest (pull pull_join)
universe u
namespace Arrange
variable {A : Type u} {θ τ : Cardinal.{0}} {T : Template} {M : Coding.Data A T θ τ}
    {U : Presentation M.order θ.ord} {j : Index θ}
variable (F : Frame U j) (z : PlanData M U) (l : Index τ)
variable {x y : Carrier M j} {p q : Cond _ U}
local notation "J" => Delivery.level j
local notation "ι" => j.toOrd.val

abbrev label (j : Index θ) := (z.book j).catalog l
abbrev projected (j : Index θ) (a : Addresses) := pull (z.project j).map (label z l j a)

theorem projected_ladder (h : Ladder (label z l j)) : Ladder (projected z l j) := by
  intro d hd p
  obtain ⟨tot,a,b,c,hi⟩ := h d hd ((z.project j).map.proj p)
  refine ⟨?_,a,b,c,?_⟩
  · intro n
    have e : (pull (z.project j).map (⨆ i, label z l j (d,n,i))).atCond p := tot n
    rw [pull_join] at e
    exact e
  · intro x h
    have e : (pull (z.project j).map (⨆ n, ⨆ i : Ici x, label z l j (d,n,i.val))).atCond p :=
      hi x h
    simp only [pull_join] at e
    exact e

include F

theorem bound (a : occurs p y) :
    ∃ t < M.frame.height y.val, ∀ x ∈ M.frame.nodes p.plan.gens J,
      M.frame.Below J x y.val → M.frame.height x ≤ t := by
  obtain ⟨o,m,g⟩ := gap a
  cases o with
  | none =>
    refine ⟨0,(F.facts.limit _ y.property).pos,?_⟩
    intro x h e
    rcases g _ h trivial with rfl|u
    · exact (lt_irrefl _ e.1).elim
    exact (u.1.asymm e.1).elim
  | some b =>
    obtain ⟨hb,lt⟩ := m _ rfl
    refine ⟨_,lt.1,?_⟩
    intro x h e
    by_contra! bad
    rcases p.good.chain J (Order.succ_le_of_lt j.toOrd.property) hb h with rfl|u|u
    · exact lt_irrefl _ bad
    · rcases g _ h u with rfl|v
      · exact lt_irrefl _ e.1
      exact v.1.asymm e.1
    exact bad.asymm u.1

theorem test (h : Ladder (label z l j)) (a : occurs p y) :
    ∃ q ≤ p, ∃ t < M.frame.height y.val, (y.val,t,.inl l) ∈ (q.plan.data J).tests := by
  obtain ⟨t,ht,small⟩ := bound F a
  let old := p.plan.data J
  let e : Entry A (Coding.Labels τ) :=
    {old with tests := insert (y.val,t,.inl l) old.tests,finiteTests := old.finiteTests.insert _}
  have ha : J ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  suffices ∃ q ≤ p, q.plan.data J = e ∧ q.plan.gens = p.plan.gens by
    obtain ⟨q,k,b,_⟩ := this
    exact ⟨q,k,t,ht,by rw [b]; exact mem_insert _ _⟩
  refine changeEntry p ha e ⟨(p.good.typed J).1,?_⟩
    ⟨Subset.rfl,subset_insert _ _⟩ ?_
  · intro x i c m
    rcases mem_insert_iff.mp m with eq|m
    · rw [(Prod.mk.inj (Prod.mk.inj eq).2).2]
      change (M.record J).named (.inl l)
      rw [Delivery.level,z.eq j]
      exact h
    exact (p.good.typed J).2 x i c m
  intro w hw
  obtain ⟨d,k⟩ := p.good.valid J ha w hw
  refine ⟨⟨d,k.chain,k.finite_dec,e.finiteTests.image _,k.anchored,k.decor,?_,?_⟩,le_rfl⟩
  · rintro x i R ⟨g,u,eq⟩
    rcases mem_insert_iff.mp u with rfl|v
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨a,ht⟩
    exact k.tested ⟨_,v,eq⟩
  · rintro x i R ⟨g,u,eq⟩ b hb less lt
    rcases mem_insert_iff.mp u with rfl|v
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ((small b hb less).not_gt lt).elim
    exact k.passes ⟨_,v,eq⟩ hb less lt

omit F in
theorem sound_mark {r : Iteration.Plan A (Coding.Labels τ)}
    (e : M.base.before J p.plan r) :
    SoundMark (projected z l j) p (marks M.base (z.earlier j) (label z l j) r) := by
  rintro d hd _ n b ⟨x,y,hx,hy,q,le,t⟩
  have eq := (point_eq x (index hd)).mp (hx.trans (point_index _).symm)
  subst x
  have k := (M.base.through M.record _ _ _).mp ((z.project j).down p)
  have sq : (z.project j).map.proj p ≤ q :=
    (M.base.through M.record _ _ _).mpr (M.base.trans k (M.base.trans e le))
  exact ⟨y,hy,(label z l j _).down sq t⟩

theorem pair {t : O} (d : (y.val,t,.inl l) ∈ (p.plan.data J).tests)
    (a : occurs p x) (lt : M.frame.Below J x.val y.val) (b : t < M.frame.height x.val) :
    ProperPair (M.cuts ι).a (M.cuts ι).b (M.cuts ι).hc
      (M.node ι x.val) (M.node ι y.val) (M.target (M.frame.height y.val))
      (projected z l j) p := by
  obtain ⟨C,hC⟩ := Moore.ladder_exists
  have ok := F.facts.pair _ x.property _ y.property lt C hC
  refine ⟨ladder_limit ok.firstL,ladder_limit ok.secondL,ladder_limit ok.thirdL,?_⟩
  have ha : J ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  have v := (p.good.valid J ha {p.plan} (M.base.sat_self _ _)).2
  have yes := v.passes (z := y.val) (t := t)
    (P := M.order.read J {p.plan} (.inl l) y.val) ⟨_,d,rfl⟩ a lt b
  change M.base.Positive J {p.plan}
    ((M.record J).test (.inl l) y.val x.val) at yes
  obtain ⟨r,⟨s,hs,e⟩,m⟩ := yes
  obtain rfl := mem_singleton_iff.mp hs
  rw [z.eq j] at m
  exact ⟨_,sound_mark z l e,m⟩

theorem tail (h : Ladder (label z l j)) {δ : Level} (lim : Reading.Limit δ)
    (sel : (sequence F).pick δ p y) :
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, (sequence F).pick i r x →
      ProperPair (M.cuts ι).a (M.cuts ι).b (M.cuts ι).hc
        (M.node ι x.val) (M.node ι y.val) (M.target (M.frame.height y.val))
        (projected z l j) r := by
  let S := sequence F
  obtain ⟨q,k,b,hb,tested⟩ := test F z l h (S.seen sel)
  have low : b < ω₁ := hb.trans (F.facts.height _ y.property)
  have e : lev b < ht y := (lv_ord ..).mp (by rw [lv_lev low,height F]; exact hb)
  obtain ⟨r,m,t,td,u,g,mem⟩ := continuity F lim (S.lower k sel) (embedCut (M.cuts ι).hc (lev b))
    ((stamp_iff F _ _).mpr e)
  refine ⟨r,m.trans k,t,td,?_⟩
  intro v w i id ti x f
  have h' := (lv_ord ..).mpr ((stamp_iff F u _).mp mem)
  rw [lv_lev low,height F] at h'
  have lt := (lt_iff F).mp (S.inc (S.lower w g) f ti)
  have ha : J ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  have eq : (y.val,b,.inl l) ∈ (v.plan.data J).tests := ((w.trans m) J ha).2.1.2 tested
  exact pair F z l eq (S.seen f) (below F f (S.lower (w.trans (m.trans k)) sel) id)
    (h'.trans lt)

abbrev chart (x : Carrier M j) :=
  Check.chart (M.cuts ι).a (M.cuts ι).b (M.node ι x.val)

theorem correct (x : Carrier M j) :
    Check.Correct (M.cuts ι).a (M.cuts ι).b (M.node ι x.val) (chart x) :=
  Check.chart_ok _ _ (M.node_count _ (F.facts.small _ x.property))
    (F.facts.initial _ x.property).2

theorem chart_height (x : Carrier M j) : (chart x).mu = ht x := by
  apply lv_inj
  exact (correct F x).mu.length.symm.trans
    ((F.facts.initial _ x.property).1.trans (height F x).symm)

theorem enum_exists (x : Carrier M j) :
    ∃ f, Check.Presentation (ht x) (M.target (M.frame.height x.val)) T.key f := by
  rw [← chart_height F]
  exact (Check.present_iff (hc := (M.cuts ι).hc) (C := fun _ _ => 0) (correct F x)).mpr
    (F.facts.present _ x.property _)

def series (h : Ladder (label z l j)) :
    Series (Cond _ U) (Carrier M j) (M.cuts ι).a (M.cuts ι).b (M.cuts ι).c T.key
      (projected z l j) where
  hc := (M.cuts ι).hc
  stream := sequence F
  node x := M.node ι x.val
  chart := chart
  word x := M.target (M.frame.height x.val)
  enum x := (enum_exists F x).choose
  good := correct F
  height := chart_height F
  limit x := by
    change Order.IsSuccLimit (lv (ht x))
    rw [height F]
    exact F.facts.limit _ x.property
  pres x := (enum_exists F x).choose_spec
  mono a b e := fun _ m => (below F a b e).2.2.1 m
  cover p v := by
    obtain ⟨q,k,x,m,b⟩ := covers F p v
    obtain ⟨r,s,i,f⟩ := (sequence F).indexed m
    exact ⟨r,s.trans k,i,x,f,b⟩
  cont lim g v h := continuity F lim g v h
  tail lim g := tail F z l h lim g

end Arrange

namespace Concrete
open Iteration.Ground
variable {θ κ : K} {T : Template}
    (table : Mixed.Block.Table T (Index κ) (Index θ)) (t : O → Moore.Word)
    {U : Presentation (Ground.data table t).order θ.ord}

theorem frame (ok : Coding.Targets T.key t) (rich : Rich (Ground.data table t).order θ.ord)
    (o : Outcome (Cond _ U) θ κ) (j : Index θ) : Arrange.Frame U j :=
  ⟨o.second.firstRegular,rich,Coding.Data.facts (aligned table t _) ok
    (fun _ h => onLevel table t h),stamp_mem table t⟩

end Concrete

end
end Moore.PsiBool
