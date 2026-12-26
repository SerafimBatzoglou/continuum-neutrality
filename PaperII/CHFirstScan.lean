import PaperII.CHFirstGraphs
/-! # Forcing the reverse-gap comparisons at every limit
Adapted from Moore.PsiScan and Neutral.LineScan. -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


namespace ReadingData
local infixr:54 " ⟹ᵇ " => implies
local infix:55 " ⟺ᵇ " => agree

def numbered (g : Data P) (X Y Z : O → Value P) (δ j k s : O) : Value P :=
  let scan := fun i v => g 16 [δ,j,k,i,v]
  let occ := occupied X Y Z
  allO ω (fun i => less i k ⟹ᵇ allO ω fun v => scan i v ⟹ᵇ less s v ⊓ occ v) ⊓
  (allO ω (fun i => less i k ⟹ᵇ allO ω fun l => less l k ⟹ᵇ allO ω fun v =>
    scan l v ⟹ᵇ scan i v ⟹ᵇ same i l) ⊓
   allO ω fun v => less s v ⟹ᵇ occ v ⟹ᵇ exO ω fun i => less i k ⊓ scan i v)

def output (g : Data P) (X Y Z : O → Value P) (δ j d k : O) : Value P :=
  exO ω fun s => exO ω fun y => exO ω fun z =>
    start X s ⊓ (firstHit X Y s y ⊓ (firstHit X Z s z ⊓
      (numbered g X Y Z δ j k s ⊓ (less z y ⟺ᵇ g 14 [d,k]))))

def comparison (g : Data P) (a b c δ j : O) : Value P :=
  exO ω₁ fun d => exO ω₁ fun t => exO ω₁ fun u => exO ω₁ fun v => exO ω₁ fun w =>
    g 10 [δ,d] ⊓ (g 10 [j,t] ⊓ (g 11 [δ,u] ⊓ (g 12 [δ,v] ⊓ (g 13 [δ,w] ⊓
      exO ω fun n => height (g 5) d t n ⊓ exO ω fun h => natZero h ⊓ allO ω fun k => less k n ⟹ᵇ
        output g (hitHeight g c δ j h a u) (hitHeight g c δ j h b v) (hitHeight g c δ j h c w) δ j d k))))


def limits (g : Data P) (a b c : O) : Value P :=
  allO ω₁ fun δ => lim δ ⟹ᵇ exO ω₁ fun d => g 10 [δ,d] ⊓
    (ladder (g 5) d ⊓ exO ω₁ fun t => less t δ ⊓
      allO ω₁ fun j => less j δ ⟹ᵇ less t j ⟹ᵇ comparison g a b c δ j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem limits_eq (a b c : O) (g : Data P) :
    eval g (values a b c) ACode.ScanSyntax.limits = limits g a b c := rfl

variable (R : ReadingData e) {i j : I} {x y : Row c} {p : Fiber e} {C : LadderTable}

theorem fixed_at {d : I} (h : D.Fixed p.base (lv d) C) (n : ℕ) (t : I) :
    Local p (R.g 5 [lv d,n,lv t]) (Check.table C d n t) :=
  fun _ l => h.2 n _ _ (Fiber.base_le l)

theorem ladder_at {d : I} (h : D.Fixed p.base (lv d) C) :
    (ladder (R.g 5) (lv d)).atCond p := by
  obtain ⟨u,m,r⟩ := (Check.ladder_iff (C := C) (d := d)).mpr h.1
  refine ⟨all_num.mpr fun n => (R.fixed_at h n d).of (u n),
    all_num.mpr fun n => all_num.mpr fun k => (imp_at ..).mpr ?_,
    all_lv.mpr fun x => (imp_at ..).mpr ?_⟩
  · intro q l e
    obtain ⟨x,a,b⟩ := m n k ((Local.ltN q n k).get e)
    exact exO_at (lv_lt x) ⟨(R.fixed_at h n x q l).mpr a,((R.fixed_at h k x).neg q l).mpr b⟩
  intro q l e
  obtain ⟨n,v⟩ := r x ((Local.lt q x d).get e)
  exact exO_at (natCast_lt_omega0 n) (((R.fixed_at h n x).neg q l).mpr v)

theorem height_at {d : I} (h : D.Fixed p.base (lv d) C) (t : I) (n : ℕ) :
    Local p (PsiBool.height (R.g 5) (lv d) (lv t) n) (Check.Height (Check.table C) d t n) := by
  refine ((R.fixed_at h n t).neg.and (Local.allN fun k =>
    (Local.ltN p k n).imp (R.fixed_at h k t))).or ?_
  refine ((zero_local p n).cast ?_).and (Local.allN fun k => R.fixed_at h k t)
  exact Check.Arithmetic.zero_iff

theorem hitHeight_at (u : p.Pick j x) (v : p.Pick i y) (ij : j < i)
    (cut : O) (d : I) (sl : Check.Slice y.node cut (Check.chart a b y.node).rank d)
    (lock : D.Fixed p.base (otp y.node cut) C) (k : ℕ) :
    Local p (hitHeight R.g c (lv i) (lv j) (0 : ℕ) cut (lv d) k)
      (k ∈ imageHeights C x.node y.node cut 0) := by
  rw [← Check.attained_eq (u.ahead v ij).sub sl]
  rw [sl.length] at lock
  refine (Local.leN p 0 k).and (Local.ex ?_)
  intro z
  have proj_at : Local p (R.g 8 [lv j,grd c z] ⊓ less (grd c z) cut) (z ∈ proj x.node cut) :=
    (R.node_at u z).and (Local.const _ _)
  exact proj_at.and (Local.selected ((Check.chart a b y.node).rank z) (R.rank_at v z)
    (R.height_at lock _ k))

variable {A B H : Set ℕ} {U V W : O → Value (Fiber e)} {f : Fiber.Scanner}

theorem numbered_at (u : Shows p U A) (v : Shows p V B) (w : Shows p W H)
    (s : (Fiber.scans e i j).pick p f) (k t : ℕ) (m : ACode.Numbered A B H t k (f k)) :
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
    obtain ⟨n,lt,eq⟩ := m.2.2 r ((Local.ltN q t r).get e) ((u.occ v w _ z (a.trans l)).mp h)
    exact exO_at (natCast_lt_omega0 n) ⟨(Local.ltN z _ _).of lt,
      (R.scan_at s k n r z (a.trans l)).mpr eq⟩

theorem output_at (u : Shows p U A) (v : Shows p V B) (w : Shows p W H)
    (s : (Fiber.scans e i j).pick p f) {d : I} {z : RowCode d} (a : (R.code d).pick p z) (k : ℕ)
    (m : ACode.RevBit A B H k (z.word k) (f k)) :
    (output R.g U V W (lv i) (lv j) (lv d) k).atCond p := by
  obtain ⟨t,b,d,start,xy,xz,num,bit⟩ := m
  exact exO_at (natCast_lt_omega0 t) (exO_at (natCast_lt_omega0 b)
    (exO_at (natCast_lt_omega0 d) ⟨(u.starts t).of start,(u.first v t b).of xy,
      (u.first w t d).of xz,R.numbered_at u v w s k t num,
      ((Local.ltN _ d b).iff (R.bit_at a k)).of bit⟩))


theorem comparison_at (u : p.Pick j x) (v : p.Pick i y)
    (ij : j < i) (lim : Limit i) (lock : D.Locked p.base a b y.node C)
    (pass : ACode.Pass C a b x.node y.node y.word) :
    (comparison R.g a b c (lv i) (lv j)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,f,s⟩ := (Fiber.scans e i j).full q
  obtain ⟨w,h,z,t⟩ := (R.code (ACode.cut y.node)).full r
  have wp := h.trans (k.trans l)
  have X := u.down wp
  have Y := v.down wp
  have L := lock.down (Fiber.base_le wp)
  have sz := (Fiber.coherent R.before t).2 _ le_rfl i y Y lim rfl
  have o := Check.chart_ok a b Y.node.small Y.node.initial
  have bnd := L.1
  rw [o.mu.length] at bnd
  let n := Reading.height (C (otp y.node ω₁)) (otp x.node ω₁)
  have hn : Check.Height (Check.table C) (ACode.cut y.node) (ACode.cut x.node) n := by
    apply Check.height_iff.mpr
    rw [ACode.cut_val Y.node.initial,ACode.cut_val X.node.initial]
  refine ⟨w,h.trans k,exO_at (lv_lt (ACode.cut y.node)) (exO_at (lv_lt (ACode.cut x.node))
    (exO_at (lv_lt (Check.chart a b y.node).first) (exO_at (lv_lt (Check.chart a b y.node).second)
      (exO_at (lv_lt (Check.chart a b y.node).last) ⟨(R.mu_at Y _).of rfl,
        (R.mu_at X _).of rfl,(R.first_at Y _).of rfl,(R.second_at Y _).of rfl,
        (R.last_at Y _).of rfl,exO_at (natCast_lt_omega0 n)
          ⟨(R.height_at bnd _ _).of hn,exO_at (natCast_lt_omega0 0)
            ⟨(zero_local w 0).of (Check.Arithmetic.zero_iff.mpr rfl),
              all_num.mpr fun g => (imp_at ..).mpr ?_⟩⟩⟩))))⟩
  intro r' r'w lt
  apply Value.down _ r'w
  have test := Fiber.works s w h x y X Y C L pass g ((Local.ltN r' _ _).get lt)
  rw [← sz] at test
  exact R.output_at
    (R.hitHeight_at X Y ij _ _ o.first L.2.1)
    (R.hitHeight_at X Y ij _ _ o.second L.2.2.1)
    (R.hitHeight_at X Y ij _ _ o.last L.2.2.2)
    ((Fiber.scans e i j).down h s) t g test

theorem limits_at (p : Fiber e) : (limits R.g a b c).atCond p := by
  refine all_lv.mpr fun δ => (imp_at ..).mpr ?_
  intro q _ e'
  have lim := (Local.limit q δ).get e'
  apply Value.regular
  intro r _
  obtain ⟨s,l,y,Y⟩ := Fiber.tall R.after r δ
  obtain ⟨u,w,f,h,k,rfl,C,_,lock,_,_,t,lt,tail⟩ := Y.refine lim
  have m := Y.down w
  have bnd := lock.1
  rw [← ACode.cut_val m.node.initial] at bnd
  refine ⟨u,w.trans l,exO_at (lv_lt (ACode.cut (f.rows δ).node)) ⟨(R.mu_at m _).of rfl,
    R.ladder_at bnd,exO_at (lv_lt t)
      ⟨(lv_ord ..).mpr lt,all_lv.mpr fun j => (imp_at ..).mpr fun v g d =>
        (imp_at ..).mpr ?_⟩⟩⟩
  intro z b j'
  have jd := (Local.lt v j δ).get d
  have tj := (Local.lt z t j).get j'
  exact R.comparison_at ⟨f,h.down (b.trans g),jd.le.trans k,rfl⟩ (m.down (b.trans g)) jd lim
    (lock.down (Fiber.base_le (b.trans g))) (tail j jd tj)

theorem valid_at (p : Fiber e) :
    (eval R.g (values a b c) ACode.ScanSyntax.valid).atCond p := by
  refine ⟨R.filtration_at p,R.extra_at p,?_⟩
  rw [limits_eq]
  exact R.limits_at p

end ReadingData
end
end PaperII.CHFirst
