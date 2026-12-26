import Moore.PsiHeight

/-!
# Local finite scan semantics
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
universe u
open Reading

def Shows (p : P) (X : O → Value P) (A : Set ℕ) :=
  ∀ n : ℕ, Local p (X n) (n ∈ A)

namespace Shows
variable {A B D : Set ℕ} {X Y Z : O → Value P}

theorem starts (x : Shows p X A) (s : ℕ) :
    Local p (start X s) (s = 0 ∨ s - 1 ∈ A) := by
  apply Local.cast _ (Check.Arithmetic.start_iff s A)
  exact (zero_local p s).or (Local.exN fun k => (x k).and (next_local p k s))

theorem hits (x : Shows p X A) (y : Shows p Y B) (s n : ℕ) :
    Local p (hit X Y s n) (Scan.Hit A B s n) := by
  exact (Local.leN p s n).and ((y n).and (Local.allN fun i =>
    (Local.leN p s i).imp ((Local.leN p i n).imp (x i).neg)))

theorem first (x : Shows p X A) (y : Shows p Y B) (s n : ℕ) :
    Local p (firstHit X Y s n) (Check.First A B s n) := by
  exact (x.hits y s n).and (Local.allN fun i =>
    (Local.ltN p i n).imp (x.hits y s i).neg)

theorem occ (x : Shows p X A) (y : Shows p Y B) (z : Shows p Z D) (s : ℕ) :
    Local p (occupied X Y Z s) (Scan.Occupied A B D s) := by
  exact (x.starts s).and ((Local.exN fun n => x.hits y s n).and (Local.exN fun n => x.hits z s n))

end Shows

namespace Series
open Reading
variable {X : Type u} {a b c : O} {K : Key} {C : Iteration.Table P}
    (R : Series P X a b c K C) {i j : Level} {x y : X}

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
theorem reads {θ : Cardinal.{0}} (T : Template) (eq : K = T.key)
    (h : Iteration.Ladder C) (ha : ω₁ < a) (ab : a < b) (bc : b < c) (lt : c < θ.ord) :
    Reads θ (groundKey P T) C := by
  subst K
  exact fun p => ⟨p,le_rfl,a,b,c,ha,ab,bc,lt,R.answers,R.filtration_at p,R.limits_at h p⟩

end Series

end
end Moore.PsiBool
