import PaperII.CHFirstChoice
/-! # Boolean graphs for the first CH order

The order decides each row as an entire ground countable set. Apply
the rank tests of Neutral.LineRows to these histories. The word graph
uses the μ-height of the node, independently of its index.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}

structure ReadingData (e : Mix.Coding (D.task K).system E) : Prop where
  before : Total P
  after : Total (Fiber e)

namespace ReadingData
variable (R : ReadingData e) {i j : I} {x y : Row c} {p : Fiber e}

def row (R : ReadingData e) (i : I) := Fiber.rowChoice R.after i

def code (R : ReadingData e) (d : I) := Fiber.codes R.before e d

def table (e : Mix.Coding (D.task K).system E) : Table (Fiber e) :=
  fun d n x => BooleanTest.pull (Fiber.projection e) (comparisons D.ladders d n x)

open Line (input indexAt)

def answers (r : ℕ) (args : List O) : Value (Fiber e) :=
  match r,args with
  | 5,[d,n,x] => table e d n x
  | 8,[i,v] => (R.row (lev i)).holds (fun x => input (x.node) v)
  | 9,[i,v,k] => (R.row (lev i)).holds (fun x => indexAt (Check.chart a b x.node).rank v = lev k)
  | 10,[i,k] => (R.row (lev i)).holds (fun x => ACode.cut x.node = lev k)
  | 11,[i,k] => (R.row (lev i)).holds (fun x => (Check.chart a b x.node).first = lev k)
  | 12,[i,k] => (R.row (lev i)).holds (fun x => (Check.chart a b x.node).second = lev k)
  | 13,[i,k] => (R.row (lev i)).holds (fun x => (Check.chart a b x.node).last = lev k)
  | 14,[i,n] => (R.code (lev i)).holds (fun z => z.word (number n) = true)
  | 15,[i,_,k] => (R.row (lev i)).holds (fun x => ACode.cut x.node = lev k)
  | 16,[i,j,n,k,t] => (Fiber.scans e (lev i) (lev j)).holds (fun f =>
      f (number n) (number k) = number t)
  | _,_ => ⊥

abbrev g := R.answers

theorem node_at (h : p.Pick i x) (z : c.ToType) :
    Local p (R.g 8 [lv i,grd c z]) (z ∈ x.node) := by
  change Local p (R.answers 8 [lv i,grd c z]) _
  rw [answers,lev_lv]
  apply ((R.row i).local_at h _).cast
  constructor
  · rintro ⟨y,e,m⟩
    obtain rfl : y = z := ToType.mk.symm.injective (Subtype.ext e)
    exact m
  exact fun m => ⟨z,rfl,m⟩

theorem rank_at (h : p.Pick i x) (z : c.ToType) (k : Level) :
    Local p (R.g 9 [lv i,grd c z,lv k]) ((Check.chart a b x.node).rank z = k) := by
  change Local p (R.answers 9 [lv i,grd c z,lv k]) _
  have e (f : c.ToType → Level) : indexAt f (grd c z) = f z := by
    rw [indexAt,dite_eq_left (show grd c z < c from z.toOrd.property)]
    exact congrArg f (ToType.mk.apply_symm_apply z)
  rw [answers,lev_lv,lev_lv]
  simp only [e]
  exact (R.row i).local_at h _

theorem mu_at (h : p.Pick i x) (k : Level) :
    Local p (R.g 10 [lv i,lv k]) (ACode.cut x.node = k) := by
  change Local p (R.answers 10 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem first_at (h : p.Pick i x) (k : Level) :
    Local p (R.g 11 [lv i,lv k]) ((Check.chart a b x.node).first = k) := by
  change Local p (R.answers 11 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem second_at (h : p.Pick i x) (k : Level) :
    Local p (R.g 12 [lv i,lv k]) ((Check.chart a b x.node).second = k) := by
  change Local p (R.answers 12 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem last_at (h : p.Pick i x) (k : Level) :
    Local p (R.g 13 [lv i,lv k]) ((Check.chart a b x.node).last = k) := by
  change Local p (R.answers 13 [lv i,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem bit_at {z : RowCode i} (h : (R.code i).pick p z) (n : ℕ) :
    Local p (R.g 14 [lv i,n]) (z.word n = true) := by
  change Local p (R.answers 14 [lv i,n]) _
  rw [answers,lev_lv,number_nat]
  exact (R.code i).local_at h _

theorem enum_at (h : p.Pick i x) (n : ℕ) (k : Level) :
    Local p (R.g 15 [lv i,n,lv k]) (ACode.cut x.node = k) := by
  change Local p (R.answers 15 [lv i,n,lv k]) _
  rw [answers,lev_lv,lev_lv]
  exact (R.row i).local_at h _

theorem scan_at {f} (h : (Fiber.scans e i j).pick p f) (n k t : ℕ) :
    Local p (R.g 16 [lv i,lv j,n,k,t]) (f n k = t) := by
  change Local p (R.answers 16 [lv i,lv j,n,k,t]) _
  rw [answers,lev_lv,lev_lv,number_nat,number_nat,number_nat]
  exact (Fiber.scans e i j).local_at h _

theorem single_lv {g : O → Value (Fiber e)} (x : Level) (h : ∀ t, Local p (g (lv t)) (x = t)) :
    (single ω₁ g).atCond p := by
  refine exO_at (lv_lt x) ⟨(h x).of rfl,all_lv.mpr fun t =>
    (imp_at ..).mpr fun q l a => ?_⟩
  exact congrArg lv ((h t _ l).mp a).symm

theorem single_nat {g : O → Value (Fiber e)} (x : ℕ) (h : ∀ t : ℕ, Local p (g t) (x = t)) :
    (single ω g).atCond p := by
  refine exO_at (natCast_lt_omega0 x) ⟨(h x).of rfl,all_num.mpr fun t =>
    (imp_at ..).mpr fun q l a => ?_⟩
  exact congrArg (fun n : ℕ => (n : O)) ((h t _ l).mp a).symm

include R in
theorem local_row (i : Level) {v : Value (Fiber e)} (h : ∀ q ≤ p, ∀ x, q.Pick i x →
    v.atCond q) : v.atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,x,a⟩ := Fiber.tall R.after q i
  exact ⟨r,k,h r (k.trans l) x a⟩

theorem functions_at (p : Fiber e) : (functions c R.g).atCond p := by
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
    obtain ⟨r,l,f,h⟩ := (Fiber.scans e i j).full q
    exact ⟨r,l,all_num.mpr fun n => all_num.mpr fun k => single_nat _ (R.scan_at h n k)⟩

theorem segment_at (s : p.Pick i x) (k : O) (d : Level)
    (h : Check.Slice (x.node) k (Check.chart a b x.node).rank d) :
    (segment R.g c (lv i) k (lv d)).atCond p := by
  refine ⟨(allO_at ..).mpr fun z => (imp_at ..).mpr fun q l e =>
    all_lv.mpr fun t => (imp_at ..).mpr ?_,
    (allO_at ..).mpr fun z => (imp_at ..).mpr fun q l e =>
      (allO_at ..).mpr fun y => (imp_at ..).mpr fun r m f =>
      all_lv.mpr fun t => all_lv.mpr fun v => (imp_at ..).mpr fun u a d₁ =>
      (imp_at ..).mpr ?_,all_lv.mpr fun t => (imp_at ..).mpr ?_⟩
  · intro r m f
    have z' : z ∈ proj (x.node) k := ⟨(R.node_at s z q l).mp e.1,e.2⟩
    obtain rfl := (R.rank_at s z t r (m.trans l)).mp f
    exact (lv_ord ..).mpr (h.1 z z')
  · intro w b d₂
    have z' : z ∈ proj (x.node) k := ⟨(R.node_at s z q l).mp e.1,e.2⟩
    have y' : y ∈ proj (x.node) k := ⟨(R.node_at s y r (m.trans l)).mp f.1,f.2⟩
    obtain rfl := (R.rank_at s z t u (a.trans (m.trans l))).mp d₁
    obtain rfl := (R.rank_at s y v w (b.trans (a.trans (m.trans l)))).mp d₂
    have eq : grd c z < grd c y ↔ z < y := ToType.mk.symm.lt_iff_lt
    exact ((Local.const w _).iff (Local.lt w _ _)).of (eq.trans (h.2.1 z z' y y'))
  · intro q l e
    obtain ⟨z,hz,eq⟩ := h.2.2 t ((lv_ord ..).mp e)
    exact exO_at (show grd c z < c from z.toOrd.property)
      ⟨⟨(R.node_at s z _ l).mpr hz.1,hz.2⟩,(R.rank_at s z t _ l).mpr eq⟩

theorem rows_at (p : Fiber e) : (rows R.g a b c).atCond p := by
  apply all_lv.mpr
  intro i
  apply R.local_row i
  intro q _ x s
  have ok := Check.chart_ok a b s.node.small s.node.initial
  refine exO_at (lv_lt (Check.chart a b x.node).mu) (exO_at (lv_lt (Check.chart a b x.node).first)
    (exO_at (lv_lt (Check.chart a b x.node).second) (exO_at (lv_lt (Check.chart a b x.node).last)
      ⟨(R.mu_at s _).of rfl,(R.first_at s _).of rfl,(R.second_at s _).of rfl,
       (R.last_at s _).of rfl,R.segment_at s _ _ ok.mu,R.segment_at s _ _ ok.first,
       R.segment_at s _ _ ok.second,R.segment_at s _ _ ok.last,(allO_at ..).mpr ?_⟩)))
  intro z
  refine (imp_at ..).mpr fun r l lt =>
    (((R.node_at s z).down l).iff (Local.const r _)).of (ok.init _ lt)

theorem filtration_at (p : Fiber e) : (filtration R.g a b c).atCond p := by
  refine ⟨R.functions_at p,R.rows_at p,all_lv.mpr fun i => all_lv.mpr fun j =>
    (imp_at ..).mpr ?_,all_lv.mpr fun i => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    (allO_at ..).mpr ?_,all_lv.mpr fun δ => (imp_at ..).mpr ?_⟩
  · intro q _ e
    refine R.local_row i fun r _ x m => R.local_row j fun s l y n =>
      all_lv.mpr fun u => all_lv.mpr fun v => (imp_at ..).mpr fun z k d => (imp_at ..).mpr ?_
    intro t g f
    obtain rfl := (R.mu_at m u z (k.trans l)).mp d
    obtain rfl := (R.mu_at n v t (g.trans k)).mp f
    exact (lv_ord ..).mpr ((m.down l).cut_lt n ((lv_ord ..).mp e))
  · intro q _ e
    have h : i ≤ j := le_of_not_gt fun f => e q le_rfl ((lv_ord ..).mpr f)
    refine R.local_row i fun r _ x m => R.local_row j fun s l y n =>
      (allO_at ..).mpr fun z => (imp_at ..).mpr ?_
    intro t k f
    apply (R.node_at n z _ k).mpr
    have z' := (R.node_at m z _ (k.trans l)).mp f
    rcases h.eq_or_lt with u|u
    · subst j
      exact (m.down l).same n ▸ z'
    exact ((m.down l).ahead n u).sub z'
  · intro z
    apply Value.regular
    intro q _
    obtain ⟨r,k,i,x,m,u⟩ := q.cover z
    exact ⟨r,k,exO_at (lv_lt i) ((R.node_at m z).of u)⟩
  · intro q _ h
    refine R.local_row δ fun r _ y m => (allO_at ..).mpr fun z => (imp_at ..).mpr ?_
    intro s k f
    apply Value.regular
    intro t l
    obtain ⟨i,lt,x,n,w⟩ := (m.down (l.trans k)).cont ((Local.limit q δ).get h)
      z ((R.node_at m z _ k).mp f)
    exact ⟨t,le_rfl,exO_at (lv_lt i) ⟨(lv_ord ..).mpr lt,(R.node_at n z).of w⟩⟩


local infixr:54 " ⟹ᵇ " => implies

def contains (k : O) : Value (Fiber e) :=
  allO ω₁ fun i => exO c fun x => R.g 8 [i,x] ⊓ same x k

def progress (k : O) : Value (Fiber e) :=
  let mem := fun i x => R.g 8 [i,x] ⊓ less x k
  allO ω₁ (fun i => allO c fun x => mem i x ⟹ᵇ exO c fun y => mem i y ⊓ less x y) ⊓
    allO ω₁ (fun i => allO ω₁ fun j => less i j ⟹ᵇ exO c fun y =>
      mem j y ⊓ allO c fun x => mem i x ⟹ᵇ less x y)

theorem contains_at (k : O) (h : ∀ X : Set c.ToType, Node a b X → HasPoint X k) :
    (R.contains k).atCond p := by
  apply all_lv.mpr
  intro i
  apply R.local_row i
  intro q _ y r
  obtain ⟨x,m,l⟩ := h _ r.node
  exact exO_at (show grd c x < c from x.toOrd.property) ⟨(R.node_at r x).of m,l⟩

theorem progress_at (k : O) (h : ∀ X : Set c.ToType, Node a b X → OpenCut X k)
    (bnd : ∀ X Y : Set c.ToType, Node a b X → Node a b Y →
      Compact.Ahead a b X Y → CutBound X Y k) :
    (R.progress k).atCond p := by
  refine ⟨all_lv.mpr fun i => R.local_row i fun q _ r s => (allO_at ..).mpr fun x =>
      (imp_at ..).mpr ?_,all_lv.mpr fun i => all_lv.mpr fun j => (imp_at ..).mpr ?_⟩
  · intro v l m
    obtain ⟨y,hy,g⟩ := h _ s.node x ⟨(R.node_at s x _ l).mp m.1,m.2⟩
    exact exO_at (show grd c y < c from y.toOrd.property)
      ⟨⟨(R.node_at s y _ l).mpr hy.1,hy.2⟩,ToType.mk.symm.strictMono g⟩
  intro q _ hq
  refine R.local_row i fun r _ x m => R.local_row j fun s l y n => ?_
  obtain ⟨u,hu,d⟩ := bnd _ _ m.node n.node ((m.down l).ahead n ((lv_ord ..).mp hq))
  refine exO_at (show grd c u < c from u.toOrd.property)
    ⟨⟨(R.node_at n u).of hu.1,hu.2⟩,(allO_at ..).mpr fun z => (imp_at ..).mpr ?_⟩
  exact fun v g e => d z ⟨(R.node_at m z v (g.trans l)).mp e.1,e.2⟩

theorem extra_at (p : Fiber e) :
    (eval R.g (values a b c) ACode.ScanSyntax.extra).atCond p :=
  ⟨R.contains_at _ (fun _ z => z.mu),R.contains_at _ (fun _ z => z.first),
    R.contains_at _ (fun _ z => z.second),
    R.progress_at _ (fun _ z => z.openMu) (fun _ _ x y => bound_mu K x.toShape y.toShape),
    R.progress_at _ (fun _ z => z.openA) (fun _ _ _ _ z => z.first),
    R.progress_at _ (fun _ z => z.openB) (fun _ _ _ _ z => z.second),
    R.progress_at _ (fun _ z => z.openC) (fun _ _ _ _ z => z.third)⟩

end ReadingData
end
end PaperII.CHFirst
