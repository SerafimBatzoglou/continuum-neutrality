import PaperII.HighPathScan

/-!
# The bounded filtration formula

Adapted from Neutral.LineRows for the given chain enumeration
and Boolean bits at slot 14.
-/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Display
open NamedGame
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {K : Game.Cuts a b c} {C : Iteration.Table P}

namespace Screen
variable (R : Screen P X K C) {i j : Level} {x y : X}

def input (Y : Set c.ToType) (v : O) : Prop :=
  ∃ z : c.ToType, grd c z = v ∧ z ∈ Y

def indexAt (f : c.ToType → Level) (v : O) : Level :=
  if h : v < c then f (ToType.mk ⟨v,h⟩) else lev 0

def answers (r : ℕ) (args : List O) : Value P :=
  match r,args with
  | 8,[i,v] => (R.row (lev i)).holds (fun x => input (R.node x) v)
  | 9,[i,v,k] => (R.row (lev i)).holds (fun x => indexAt (R.chart x).rank v = lev k)
  | 10,[i,k] => (R.row (lev i)).holds (fun x => R.stream.ht x = lev k)
  | 11,[i,k] => (R.row (lev i)).holds (fun x => (R.chart x).first = lev k)
  | 12,[i,k] => (R.row (lev i)).holds (fun x => (R.chart x).second = lev k)
  | 13,[i,k] => (R.row (lev i)).holds (fun x => (R.chart x).last = lev k)
  | 14,[i,n] => Value.close (fun p => ∃ x, R.stream.pick (lev i) p x ∧
      (R.word x (number n)).atCond p)
  | 15,[i,n,k] => (R.row (lev i)).holds (fun x => R.enum x (number n) = lev k)
  | 16,[i,j,n,k,t] => (R.scanner (lev i) (lev j)).holds (fun f =>
      f (number n) (number k) = number t)
  | _,_ => ⊥

abbrev g := data (tab (comparisons C)) ⊥ (unary R.key) R.answers

theorem node_at (h : R.stream.pick i p x) (z : c.ToType) :
    Local p (R.g 8 [lv i,grd c z]) (z ∈ R.node x) := by
  change Local p (R.answers 8 [lv i,grd c z]) _
  rw [answers,lev_lv]
  apply ((R.row i).local_at h _).cast
  constructor
  · rintro ⟨y,e,m⟩
    obtain rfl : y = z := ToType.mk.symm.injective (Subtype.ext e)
    exact m
  exact fun m => ⟨z,rfl,m⟩

theorem rank_at (h : R.stream.pick i p x) (z : c.ToType) (k : Level) :
    Local p (R.g 9 [lv i,grd c z,lv k]) ((R.chart x).rank z = k) := by
  change Local p (R.answers 9 [lv i,grd c z,lv k]) _
  have e (f : c.ToType → Level) : indexAt f (grd c z) = f z := by
    rw [indexAt,dite_eq_left (show grd c z < c from z.toOrd.property)]
    exact congrArg f (ToType.mk.apply_symm_apply z)
  rw [answers,lev_lv,lev_lv]
  simp only [e]
  exact (R.row i).local_at h _

theorem mu_at (h : R.stream.pick i p x) (k : Level) :
    Local p (R.g 10 [lv i,lv k]) (R.stream.ht x = k) := by
  change Local p (R.answers 10 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem first_at (h : R.stream.pick i p x) (k : Level) :
    Local p (R.g 11 [lv i,lv k]) ((R.chart x).first = k) := by
  change Local p (R.answers 11 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem second_at (h : R.stream.pick i p x) (k : Level) :
    Local p (R.g 12 [lv i,lv k]) ((R.chart x).second = k) := by
  change Local p (R.answers 12 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem last_at (h : R.stream.pick i p x) (k : Level) :
    Local p (R.g 13 [lv i,lv k]) ((R.chart x).last = k) := by
  change Local p (R.answers 13 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem bit_at (h : R.stream.pick i p x) (n : ℕ) :
    Stable p (R.g 14 [lv i,n]) (R.word x n) := by
  change Stable p (R.answers 14 [lv i,n]) _
  rw [answers,lev_lv,number_nat]
  intro q e
  constructor
  · intro l
    apply Value.regular
    intro t k
    obtain ⟨r,b,y,z,g⟩ := l t k
    obtain rfl := R.stream.same z (R.stream.lower (b.trans (k.trans e)) h)
    exact ⟨r,b,g⟩
  exact fun v t k => ⟨t,le_rfl,x,R.stream.lower (k.trans e) h,Value.down _ k v⟩

theorem enum_at (h : R.stream.pick i p x) (n : ℕ) (k : Level) :
    Local p (R.g 15 [lv i,n,lv k]) (R.enum x n = k) := by
  change Local p (R.answers 15 [lv i,n,lv k]) _
  rw [answers,lev_lv,lev_lv,number_nat]
  exact (R.row i).local_at h _

theorem scan_at {f} (h : (R.scanner i j).pick p f) (n k t : ℕ) :
    Local p (R.g 16 [lv i,lv j,n,k,t]) (f n k = t) := by
  change Local p (R.answers 16 [lv i,lv j,n,k,t]) _
  rw [answers,lev_lv,lev_lv,number_nat,number_nat,number_nat]
  exact (R.scanner i j).local_at h _

theorem single_lv {g : O → Value P} (x : Level) (h : ∀ t, Local p (g (lv t)) (x = t)) :
    (single ω₁ g).atCond p := by
  refine exO_at (lv_lt x) ⟨(h x).of rfl,all_lv.mpr fun t =>
    (imp_at ..).mpr fun q l a => ?_⟩
  exact congrArg lv ((h t _ l).mp a).symm

theorem single_nat {g : O → Value P} (x : ℕ) (h : ∀ t : ℕ, Local p (g t) (x = t)) :
    (single ω g).atCond p := by
  refine exO_at (natCast_lt_omega0 x) ⟨(h x).of rfl,all_num.mpr fun t =>
    (imp_at ..).mpr fun q l a => ?_⟩
  exact congrArg (fun n : ℕ => (n : O)) ((h t _ l).mp a).symm

theorem local_row (i : Level) {v : Value P} (h : ∀ q ≤ p, ∀ x, R.stream.pick i q x →
    v.atCond q) : v.atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,x,a⟩ := R.stream.total i q
  exact ⟨r,k,h r (k.trans l) x a⟩

theorem functions_at (p : P) : (functions c R.g).atCond p := by
  refine ⟨all_lv.mpr ?_,all_lv.mpr ?_,all_lv.mpr ?_,all_lv.mpr ?_,all_lv.mpr ?_,
    all_lv.mpr ?_,all_lv.mpr ?_⟩
  · exact fun i => R.local_row i fun q _ _ z => (allO_at ..).mpr fun x =>
      single_lv _ (R.rank_at z x)
  · exact fun i => R.local_row i fun q _ _ z => single_lv _ (R.mu_at z)
  · exact fun i => R.local_row i fun q _ _ z => single_lv _ (R.first_at z)
  · exact fun i => R.local_row i fun q _ _ z => single_lv _ (R.second_at z)
  · exact fun i => R.local_row i fun q _ _ z => single_lv _ (R.last_at z)
  · exact fun i => R.local_row i fun q _ _ z => all_num.mpr fun n =>
      single_lv _ (R.enum_at z n)
  · refine fun i => all_lv.mpr fun j => Value.regular _ ?_
    intro q _
    obtain ⟨r,l,f,h⟩ := (R.scanner i j).full q
    exact ⟨r,l,all_num.mpr fun n => all_num.mpr fun k => single_nat _ (R.scan_at h n k)⟩

theorem segment_at (s : R.stream.pick i p x) (k : O) (d : Level)
    (h : Check.Slice (R.node x) k (R.chart x).rank d) :
    (segment R.g c (lv i) k (lv d)).atCond p := by
  refine ⟨(allO_at ..).mpr fun z => (imp_at ..).mpr fun q l e =>
    all_lv.mpr fun t => (imp_at ..).mpr ?_,
    (allO_at ..).mpr fun z => (imp_at ..).mpr fun q l e =>
      (allO_at ..).mpr fun y => (imp_at ..).mpr fun r m f =>
      all_lv.mpr fun t => all_lv.mpr fun v => (imp_at ..).mpr fun u a d₁ =>
      (imp_at ..).mpr ?_,all_lv.mpr fun t => (imp_at ..).mpr ?_⟩
  · intro r m f
    have z' : z ∈ proj (R.node x) k := ⟨(R.node_at s z q l).mp e.1,e.2⟩
    obtain rfl := (R.rank_at s z t r (m.trans l)).mp f
    exact (lv_ord ..).mpr (h.1 z z')
  · intro w b d₂
    have z' : z ∈ proj (R.node x) k := ⟨(R.node_at s z q l).mp e.1,e.2⟩
    have y' : y ∈ proj (R.node x) k := ⟨(R.node_at s y r (m.trans l)).mp f.1,f.2⟩
    obtain rfl := (R.rank_at s z t u (a.trans (m.trans l))).mp d₁
    obtain rfl := (R.rank_at s y v w (b.trans (a.trans (m.trans l)))).mp d₂
    have eq : grd c z < grd c y ↔ z < y := ToType.mk.symm.lt_iff_lt
    exact ((Local.const w _).iff (Local.lt w _ _)).of (eq.trans (h.2.1 z z' y y'))
  · intro q l e
    obtain ⟨z,hz,eq⟩ := h.2.2 t ((lv_ord ..).mp e)
    exact exO_at (show grd c z < c from z.toOrd.property)
      ⟨⟨(R.node_at s z _ l).mpr hz.1,hz.2⟩,(R.rank_at s z t _ l).mpr eq⟩

theorem rows_at (p : P) : (rows R.g a b c).atCond p := by
  apply all_lv.mpr
  intro i
  apply R.local_row i
  intro q _ x s
  have ok := R.good x
  refine exO_at (lv_lt (R.chart x).mu) (exO_at (lv_lt (R.chart x).first)
    (exO_at (lv_lt (R.chart x).second) (exO_at (lv_lt (R.chart x).last)
      ⟨(R.mu_at s _).of (R.height x).symm,(R.first_at s _).of rfl,(R.second_at s _).of rfl,
       (R.last_at s _).of rfl,R.segment_at s _ _ ok.mu,R.segment_at s _ _ ok.first,
       R.segment_at s _ _ ok.second,R.segment_at s _ _ ok.last,(allO_at ..).mpr ?_⟩)))
  intro z
  refine (imp_at ..).mpr fun r l lt =>
    (((R.node_at s z).down l).iff (Local.const r _)).of (ok.init _ lt)

theorem filtration_at (p : P) : (filtration R.g a b c).atCond p := by
  refine ⟨R.functions_at p,R.rows_at p,all_lv.mpr fun i => all_lv.mpr fun j =>
    (imp_at ..).mpr ?_,all_lv.mpr fun i => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    (allO_at ..).mpr ?_,all_lv.mpr fun δ => (imp_at ..).mpr ?_⟩
  · intro q _ e
    refine R.local_row i fun r _ x m => R.local_row j fun s l y n =>
      all_lv.mpr fun u => all_lv.mpr fun v => (imp_at ..).mpr fun z k d => (imp_at ..).mpr ?_
    intro t g f
    obtain rfl := (R.mu_at m u z (k.trans l)).mp d
    obtain rfl := (R.mu_at n v t (g.trans k)).mp f
    exact (lv_ord ..).mpr (R.stream.inc (R.stream.lower l m) n ((lv_ord ..).mp e))
  · intro q _ e
    have h : i ≤ j := le_of_not_gt fun f => e q le_rfl ((lv_ord ..).mpr f)
    refine R.local_row i fun r _ x m => R.local_row j fun s l y n =>
      (allO_at ..).mpr fun z => (imp_at ..).mpr ?_
    intro t k f
    apply (R.node_at n z _ k).mpr
    have z' := (R.node_at m z _ (k.trans l)).mp f
    rcases h.eq_or_lt with u|u
    · subst j
      exact R.stream.same (R.stream.lower l m) n ▸ z'
    exact R.mono (R.stream.lower l m) n u z'
  · intro z
    apply Value.regular
    intro q _
    obtain ⟨r,k,i,x,m,u⟩ := R.cover q z
    exact ⟨r,k,exO_at (lv_lt i) ((R.node_at m z).of u)⟩
  · intro q _ h
    refine R.local_row δ fun r _ y m => (allO_at ..).mpr fun z => (imp_at ..).mpr ?_
    intro s k f
    apply Value.regular
    intro t l
    obtain ⟨v,u,i,lt,x,n,w⟩ := R.cont ((Local.limit q δ).get h) (R.stream.lower (l.trans k) m)
      z ((R.node_at m z _ k).mp f)
    exact ⟨v,u,exO_at (lv_lt i) ⟨(lv_ord ..).mpr lt,(R.node_at n z).of w⟩⟩


end Screen

end Display

end
end PaperII.HighPath
