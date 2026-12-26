import PaperII.HighSecondPins

/-! # Assembling every moving-key filtration

This step localizes an arbitrary final real and ladder system at a
common prefix. Local agreement on four rows suffices for the ladder
test, even when the full ladder name has no single catalogue index.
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

abbrev chart (x : Carrier i) := Check.chart (cuts i).a (cuts i).b (point i x.val)

theorem correct (x : Carrier i) :
    Check.Correct (cuts i).a (cuts i).b (point i x.val) (chart x) :=
  Check.chart_ok _ _ ((data blankTable words).node_count _ ((facts i).small _ x.property))
    ((facts i).initial _ x.property).2

theorem chart_height (x : Carrier i) : (chart x).mu = ht x := by
  apply PsiBool.lv_inj
  exact (correct x).mu.length.symm.trans
    (((facts i).initial _ x.property).1.trans (height x).symm)

def series (full : A.b.Full) {C : Table (Cond _ A.R)} (good : Ladder C)
    {B : Table (Cond _ T)} (e : ∀ j p, (B j).atCond p ↔ (C j).atCond (π.map.proj p)) :
    PsiBool.MovingSeries (Cond _ T) (Carrier i) (cuts i).a (cuts i).b (cuts i).c D.key B where
  hc := (cuts i).hc
  stream := D.sequence hi
  node x := point i x.val
  chart := chart
  word x := x.word
  enum x := x.pres.choose
  good := correct
  height := chart_height
  limit x := by
    change Order.IsSuccLimit (lv (ht x))
    rw [height]
    exact (facts i).limit _ x.property
  localK x := x.key
  pres x := x.pres.choose_spec
  agrees h := ((D.sequence hi).seen h).2.2
  mono a b e := fun _ m => (D.below hi a b e).2.2.1 m
  cover p v := by
    obtain ⟨q,k,x,m,b⟩ := D.covers hi p v
    obtain ⟨r,s,j,f⟩ := (D.sequence hi).indexed m
    exact ⟨r,s.trans k,j,x,f,b⟩
  cont lim g v h := D.continuity hi lim g v h
  tail := by
    intro δ p y lim sel
    obtain ⟨q,l,j,k⟩ := Neutral.Local.pull_rows π.map full.2 good e
      (Neutral.Local.needed (cuts i).a (cuts i).b (point i y.val)) p
    obtain ⟨v,b,t,td,pass⟩ := D.tail hi A π j (full.2.1 j) lim ((D.sequence hi).lower l sel)
    refine ⟨v,b.trans l,t,td,?_⟩
    intro r hr n hn hn' x pick
    exact Neutral.Local.change (k r (hr.trans b)) (pass r hr n hn hn' x pick)

def Writes (D : Release T) : Prop :=
  ∀ j, j < θ.ord → 1 < j → ∀ (V : P.Page j) (ρ : Restriction T V.R) (k : Index κ),
    PsiBool.Writes D.key (fun n => pull ρ.map (V.b.book k n))

theorem supply (write : D.Writes) : PsiBool.ScheduledSupply (Cond _ T) θ := by
  apply PsiBool.combine
  intro r C good
  have cc := P.chain.2
  obtain ⟨a,ha,hr⟩ := name_local P.h.regular P.high cc (mk_nat.trans_lt P.high) r
  obtain ⟨d,hd,ht⟩ := name_local P.h.regular P.high cc (table_size.trans_lt P.h.large) C
  have one : 1 < θ.ord := by simpa using (isSuccLimit_ord P.high.le).succ_lt P.pos
  let j := max (max a d) (Order.succ 1)
  have hj : j < θ.ord := max_lt (max_lt ha hd) ((isSuccLimit_ord P.high.le).succ_lt one)
  have pos : 1 < j := (Order.lt_succ _).trans_le (le_max_right _ _)
  obtain ⟨A,f⟩ := P.full hj pos.le
  obtain ⟨π⟩ := restriction T A.R hj.le
  obtain ⟨x,hx⟩ := hr j ((le_max_left _ _).trans (le_max_left _ _)) hj.le A.R π
  obtain ⟨Y,hy⟩ := ht j ((le_max_right _ _).trans (le_max_left _ _)) hj.le A.R π
  have g := reflect_ladder π hj.le good hy
  let rows := D.series hj A π f g hy
  exact ⟨_,rows.reads good (ord_high j) (ord_lt_ord.mpr (a_lt_b j)) (ord_lt_ord.mpr (b_lt_c j))
    (ord_lt_ord.mpr (P.h.c_lt j hj)),
    Neutral.Local.writes π.map (A.b.checked f) (write j hj pos A π) hx⟩

end Release
end Program
end
end PaperII.HighSecond
