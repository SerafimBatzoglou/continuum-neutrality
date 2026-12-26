import PaperII.HighSecondOutcome

/-! # Row witnesses with a Boolean key

Adapt Moore.PsiRows, PsiLocalTruth, PsiFiltration, PsiPresent, PsiHeight
and PsiScan to a moving key. Only bits strictly below the selected
height need to be fixed on the cone of that row. In particular, choosing
the row does not require deciding the entire key.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Cardinal Set Moore.Reading
universe u

structure MovingSeries (P : Type) [Preorder P] (X : Type u) (a b c : O) (K : Word P)
    (C : Iteration.Table P) where
  hc : ω₁ < c
  stream : Sequence P X
  node : X → Set c.ToType
  chart : X → Check.Chart c
  word : X → Moore.Word
  enum : X → ℕ → Level
  good : ∀ x, Check.Correct a b (node x) (chart x)
  height : ∀ x, (chart x).mu = stream.ht x
  limit : ∀ x, Order.IsSuccLimit (lv (stream.ht x))
  localK : X → Key
  pres : ∀ x, Check.Presentation (stream.ht x) (word x) (localK x) (enum x)
  agrees : ∀ {i p x}, stream.pick i p x → ∀ j < stream.ht x, Local p (K (lv j)) (j ∈ localK x)
  mono : ∀ {i j p x y}, stream.pick i p x → stream.pick j p y → i < j → node x ⊆ node y
  cover : ∀ p z, ∃ q ≤ p, ∃ i x, stream.pick i q x ∧ z ∈ node x
  cont : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∀ z ∈ node y, ∃ q ≤ p, ∃ i < δ, ∃ x, stream.pick i q x ∧ z ∈ node x
  tail : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, stream.pick i r x →
      ProperPair a b hc (node x) (node y) (word y) C r

namespace MovingSeries
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P} (R : MovingSeries P X a b c K C)
    {i j : Level} {x y : X}

theorem row_limit (y : X) : Order.IsSuccLimit (otp (R.node y) ω₁) := by
  rw [(R.good y).mu.length,R.height]
  exact R.limit y

theorem predecessor (s : R.stream.pick i p x) (t : R.stream.pick j p y)
    (lt : i < j) : R.node x ⊆ R.node y := R.mono s t lt

end MovingSeries

namespace MovingSeries

open Reading
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P}
    (R : MovingSeries P X a b c K C) {i j : Level} {x y : X}

abbrev Scan := ℕ → ℕ → ℕ

def row (i : Level) : Choice P X :=
  ⟨R.stream.pick i,R.stream.lower,R.stream.same,R.stream.total i⟩

def obligation (δ j : Level) (p : P) (f : Scan) : Prop :=
  ∀ q ≤ p, ∀ x y, R.stream.pick j q x → R.stream.pick δ q y → j < δ →
    ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C q →
    ∃ m, SoundMark C q m ∧ Mark.Ready m a b (R.node x) (R.node y) ∧
      Check.Passes (Check.table (Mark.guess m)) a b (R.node x) (R.chart x) (R.chart y) (R.word y) f

theorem scan_possible (δ j : Level) (p : P) : ∃ q ≤ p, ∃ f, R.obligation δ j q f := by
  by_cases h : ∃ q ≤ p, ∃ x y, R.stream.pick j q x ∧ R.stream.pick δ q y ∧ j < δ ∧
      ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C q
  · obtain ⟨q,l,x,y,m,n,e,t⟩ := h
    obtain ⟨d,s,ready,pass⟩ := t.pins
    obtain ⟨f,g⟩ := (Check.passes_iff (hc := R.hc) (R.mono m n e)
      (R.good x) (R.good y)).mpr pass
    refine ⟨q,l,f,?_⟩
    intro r k u v a b _ _
    obtain rfl := R.stream.same a (R.stream.lower k m)
    obtain rfl := R.stream.same b (R.stream.lower k n)
    refine ⟨d,?_,ready,g⟩
    intro δ lt lim n x j
    obtain ⟨y,eq,a⟩ := s δ lt lim n x j
    exact ⟨y,eq,Value.down _ k a⟩
  exact ⟨p,le_rfl,fun _ _ => 0,fun q k x y a b e t => (h ⟨q,k,x,y,a,b,e,t⟩).elim⟩

theorem scans (δ j : Level) : ∃ D : Choice P Scan, ∀ p f, D.pick p f → R.obligation δ j p f :=
  Choice.choose _ (R.scan_possible δ j) (fun _ _ _ l e q k => e q (k.trans l))

def scanner (δ j : Level) := (R.scans δ j).choose

end MovingSeries

namespace MovingSeries

open Reading
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P}
    (R : MovingSeries P X a b c K C) {i j : Level} {x y : X}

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
  | 14,[i,n] => (R.row (lev i)).holds (fun x => R.word x (number n) = true)
  | 15,[i,n,k] => (R.row (lev i)).holds (fun x => R.enum x (number n) = lev k)
  | 16,[i,j,n,k,t] => (R.scanner (lev i) (lev j)).holds (fun f =>
      f (number n) (number k) = number t)
  | _,_ => ⊥

abbrev g := data (tab (comparisons C)) ⊥ (unary K) R.answers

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
    Local p (R.g 14 [lv i,n]) (R.word x n = true) := by
  change Local p (R.answers 14 [lv i,n]) _
  rw [answers,lev_lv,number_nat]
  exact (R.row i).local_at h _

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

end MovingSeries

namespace MovingSeries
open Reading.Check.Arithmetic

open Reading
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P}
    (R : MovingSeries P X a b c K C) {i j : Level} {x y : X}

theorem static_at (r i j k : ℕ) (p : P) :
    Local p (liftGrid P (static r) [i,j,k]) (graph (static r) i j k) := by
  simp only [liftGrid,List.map_cons,List.map_nil,obj_nat]
  exact (Local.const _ _).cast (Moore.Arithmetic.has_iff _ _ _ _)

theorem add_at (i j k : ℕ) (p : P) :
    Local p (R.g 17 [i,j,k]) (graph (static 17) i j k) := static_at 17 i j k p

theorem mul_at (i j k : ℕ) (p : P) :
    Local p (R.g 18 [i,j,k]) (graph (static 18) i j k) := static_at 18 i j k p

theorem laws : Laws (graph (static 17)) (graph (static 18)) :=
  laws_exist.choose_spec.choose_spec

theorem pairing_at (i j k : ℕ) (p : P) :
    Local p (pairing R.g i j k) (Pairing (graph (static 17)) (graph (static 18)) i j k) := by
  refine Local.or ((Local.ltN p i j).and (Local.exN ?_))
    ((Local.ltN p i j).neg.and (Local.exN ?_))
  · exact fun v => (R.mul_at _ _ _ _).and (R.add_at _ _ _ _)
  exact fun v => Local.exN fun w => (R.mul_at _ _ _ _).and
    ((R.add_at _ _ _ _).and (R.add_at _ _ _ _))

theorem even_at (i j k : ℕ) (p : P) :
    Local p (even R.g i j k) (2 * Nat.pair i j = k) := by
  apply Local.cast _ (even_iff laws i j k)
  exact Local.exN fun v => (R.pairing_at i j v p).and (R.add_at _ _ _ _)

theorem odd_at (j k : ℕ) (p : P) :
    Local p (odd R.g j k) (2 * j + 1 = k) := by
  apply Local.cast _ (odd_iff laws j k)
  exact Local.exN fun v => (R.add_at j j v p).and (next_local p v k)

theorem present_at (s : R.stream.pick i p x) :
    (present R.g (lv i) (lv (R.stream.ht x))).atCond p := by
  obtain ⟨bound,onto,inj,ord,key⟩ := R.pres x
  refine ⟨all_num.mpr fun n => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_num.mpr fun m => all_num.mpr fun n => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q l u => (imp_at ..).mpr ?_,
    all_num.mpr fun m => all_num.mpr fun n => all_lv.mpr fun j => all_lv.mpr fun k =>
      (imp_at ..).mpr fun q l u => (imp_at ..).mpr ?_,
    all_num.mpr fun n => all_lv.mpr fun j => (imp_at ..).mpr ?_⟩
  · intro q l e
    obtain rfl := (R.enum_at s n j q l).mp e
    exact (lv_ord ..).mpr (bound n)
  · intro q l e
    obtain ⟨n,b⟩ := onto j ((lv_ord ..).mp e)
    exact exO_at (natCast_lt_omega0 n) ((R.enum_at s n j q l).mpr b)
  · intro r k e
    have a := (R.enum_at s n j q l).mp u
    have b := (R.enum_at s m j r (k.trans l)).mp e
    exact (Local.eqN r m n).of (inj m n (b.trans a.symm))
  · intro r d e
    obtain rfl := (R.enum_at s m j q l).mp u
    obtain rfl := (R.enum_at s n k r (d.trans l)).mp e
    refine ((Local.lt r _ _).iff (Local.exN (F := fun t =>
      2 * Nat.pair m n = t ∧ R.word x t = true) ?_)).of ?_
    · exact fun t => (R.even_at m n t r).and ((R.bit_at s t).down (d.trans l))
    simpa using ord m n
  · intro q l e
    obtain rfl := (R.enum_at s n j q l).mp e
    refine (((R.agrees s _ (bound n)).down l).iff (Local.exN (F := fun t =>
      2 * n + 1 = t ∧ R.word x t = true) ?_)).of ?_
    · exact fun t => (R.odd_at n t q).and ((R.bit_at s t).down l)
    simpa using key n

end MovingSeries

namespace MovingSeries
open Moore.Iteration

open Reading
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P}
    (R : MovingSeries P X a b c K C) {i j : Level} {x y : X}

theorem hitHeight_at (h : Iteration.Ladder C) (u : R.stream.pick j p x)
    (v : R.stream.pick i p y) (ij : j < i) {m : Mark} (sound : SoundMark C p m)
    (cut : O) (d : Level) (sl : Check.Slice (R.node y) cut (R.chart y).rank d)
    (lim : Order.IsSuccLimit (otp (R.node y) cut))
    (lock : Mark.Locks m (R.node x) (R.node y) cut) (n k : ℕ) :
    Local p (hitHeight R.g c (lv i) (lv j) n cut (lv d) k)
      (k ∈ Check.Attained (Check.table (Mark.guess m)) (R.node x) cut (R.chart y).rank d n) := by
  obtain ⟨γ,fixed,high⟩ := lock
  rw [sl.length] at fixed lim
  refine (Local.leN p n k).and (Local.ex ?_)
  intro z
  have proj_at : Local p (R.g 8 [lv j,grd c z] ⊓ less (grd c z) cut) (z ∈ proj (R.node x) cut) :=
    (R.node_at u z).and (Local.const _ _)
  refine proj_at.left fun hz =>
    Local.selected ((R.chart y).rank z) (R.rank_at v z) (locked_height h sound lim fixed ?_ k)
  exact (sl.rank ⟨R.mono u v ij hz.1,hz.2⟩).symm.trans_le (high z hz)

end MovingSeries

namespace MovingSeries

open Reading
variable {X : Type u} {a b c : O} {K : Word P} {C : Iteration.Table P}
    (R : MovingSeries P X a b c K C) {i j : Level} {x y : X}

variable {A B D : Set ℕ} {U V W : O → Value P} {f : Scan}

theorem numbered_at (u : Shows p U A) (v : Shows p V B) (w : Shows p W D)
    (s : (R.scanner i j).pick p f) (k t : ℕ) (m : Check.Numbering A B D t k (f k)) :
    (numbered R.g U V W (lv i) (lv j) k t).atCond p := by
  refine ⟨all_num.mpr fun n => (imp_at ..).mpr fun q l e =>
    all_num.mpr fun r => (imp_at ..).mpr ?_,
    all_num.mpr fun n => (imp_at ..).mpr fun q l e =>
    all_num.mpr fun b => (imp_at ..).mpr fun r a h =>
    all_num.mpr fun z => (imp_at ..).mpr fun g c y => (imp_at ..).mpr ?_,
    all_num.mpr fun r => (imp_at ..).mpr fun q l e => (imp_at ..).mpr ?_⟩
  · intro z a h
    obtain rfl := (R.scan_at s k n r z (a.trans l)).mp h
    have b := m.1 n ((Local.ltN q n k).get e)
    exact ⟨(Local.ltN z _ _).of b.1,(u.occ v w _ z (a.trans l)).mpr b.2⟩
  · intro d j' x
    have u' := (R.scan_at s k b z g (c.trans (a.trans l))).mp y
    have v' := (R.scan_at s k n z d (j'.trans (c.trans (a.trans l)))).mp x
    exact (Local.eqN d n b).of
      (m.2.1 n ((Local.ltN q n k).get e) b ((Local.ltN r b k).get h) (v'.trans u'.symm))
  · intro z a h
    obtain ⟨n,lt,eq⟩ := m.2.2 r ((Local.ltN q r t).get e) ((u.occ v w _ z (a.trans l)).mp h)
    exact exO_at (natCast_lt_omega0 n) ⟨(Local.ltN z _ _).of lt,
      (R.scan_at s k n r z (a.trans l)).mpr eq⟩

theorem output_at (u : Shows p U A) (v : Shows p V B) (w : Shows p W D)
    (s : (R.scanner i j).pick p f) (a : R.stream.pick i p y) (k : ℕ)
    (m : Check.Bit A B D k (R.word y k) (f k)) :
    (output R.g U V W (lv i) (lv j) k).atCond p := by
  obtain ⟨t,b,d,start,xy,xz,num,bit⟩ := m
  exact exO_at (natCast_lt_omega0 t) (exO_at (natCast_lt_omega0 b)
    (exO_at (natCast_lt_omega0 d) ⟨(u.starts t).of start,(u.first v t b).of xy,
      (u.first w t d).of xz,R.numbered_at u v w s k t num,
      ((Local.ltN _ d b).iff (R.bit_at a k)).of bit⟩))

theorem comparison_at (h : Iteration.Ladder C) (u : R.stream.pick j p x) (v : R.stream.pick i p y)
    (e : j < i) (m : ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C p) :
    (comparison R.g a b c (lv i) (lv j)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,f,s⟩ := (R.scanner i j).full q
  have rp := k.trans l
  have X := R.stream.lower rp u
  have Y := R.stream.lower rp v
  have atR : ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C r := by
    obtain ⟨pin,agree,z⟩ := m.pins
    refine ⟨m.first,m.second,m.last,pin,?_,z⟩
    intro d hd lim n t j
    obtain ⟨x,eq,w⟩ := agree d hd lim n t j
    exact ⟨x,eq,Value.down _ rp w⟩
  obtain ⟨d,sound,locks,n,height,pass⟩ := (R.scans i j).choose_spec _ _ s r le_rfl _ _ X Y e atR
  have lim := R.row_limit y
  have lo := locks.1
  rw [(R.good y).mu.length] at lim lo
  rw [(R.good x).mu.length] at lo
  have test := (locked_height h sound (d := (R.chart y).mu) (x := (R.chart x).mu)
    lim lo le_rfl n).of height
  refine ⟨r,k,exO_at (lv_lt (R.chart y).mu) (exO_at (lv_lt (R.chart x).mu)
    (exO_at (lv_lt (R.chart y).first) (exO_at (lv_lt (R.chart y).second)
      (exO_at (lv_lt (R.chart y).last) ⟨(R.mu_at Y _).of (R.height y).symm,
        (R.mu_at X _).of (R.height x).symm,(R.first_at Y _).of rfl,(R.second_at Y _).of rfl,
        (R.last_at Y _).of rfl,exO_at (natCast_lt_omega0 n)
          ⟨test,all_num.mpr fun t => (imp_at ..).mpr ?_⟩⟩))))⟩
  intro z w lt
  apply Value.down _ w
  exact R.output_at
    (R.hitHeight_at h X Y e sound _ _ (R.good y).first m.first locks.2.1 n)
    (R.hitHeight_at h X Y e sound _ _ (R.good y).second m.second locks.2.2.1 n)
    (R.hitHeight_at h X Y e sound _ _ (R.good y).last m.last locks.2.2.2 n)
    s Y t (pass t ((Local.ltN z _ _).get lt))

theorem limits_at (h : Iteration.Ladder C) (p : P) : (limits R.g a b c).atCond p := by
  refine all_lv.mpr fun δ => (imp_at ..).mpr ?_
  intro q _ e
  have lim := (Local.limit q δ).get e
  apply Value.regular
  intro r _
  obtain ⟨s,l,y,Y⟩ := R.stream.total δ r
  obtain ⟨u,w,t,lt,tail⟩ := R.tail lim Y
  have m := R.stream.lower w Y
  refine ⟨u,w.trans l,exO_at (lv_lt (R.stream.ht y)) ⟨(R.mu_at m _).of rfl,
    ladder_at h (lv_lt _) (R.limit y) u,R.present_at m,exO_at (lv_lt t)
      ⟨(lv_ord ..).mpr lt,all_lv.mpr fun j => (imp_at ..).mpr fun v k d =>
        (imp_at ..).mpr ?_⟩⟩⟩
  intro z g j'
  have jd := (Local.lt v j δ).get d
  have tj := (Local.lt z t j).get j'
  refine R.local_row j fun x h' b X => ?_
  have xu := h'.trans (g.trans k)
  exact R.comparison_at h X (R.stream.lower xu m) jd (tail x xu j jd tj b X)

include R in
theorem reads {θ : Cardinal.{0}}
    (h : Iteration.Ladder C) (ha : ω₁ < a) (ab : a < b) (bc : b < c) (lt : c < θ.ord) :
    Reads θ K C := by
  exact fun p => ⟨p,le_rfl,a,b,c,ha,ab,bc,lt,R.answers,R.filtration_at p,R.limits_at h p⟩

end MovingSeries

end
end Moore.PsiBool
