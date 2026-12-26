import Neutral.LineRows

/-!
# Direct local scans. Adapted from Moore.PsiHeight and PsiScan.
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

namespace Line
open Reading
variable {X : Type u} {a b c : O} {C : Iteration.Table P}
    (R : Line P X a b c C) {i j : Level} {x y : X}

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
    (m : Check.Bit A B D k (R.word k) (f k)) :
    (output R.g U V W (lv i) (lv j) k).atCond p := by
  obtain ⟨t,b,d,start,xy,xz,num,bit⟩ := m
  exact exO_at (natCast_lt_omega0 t) (exO_at (natCast_lt_omega0 b)
    (exO_at (natCast_lt_omega0 d) ⟨(u.starts t).of start,(u.first v t b).of xy,
      (u.first w t d).of xz,R.numbered_at u v w s k t num,
      ((Local.ltN _ d b).iff (R.bit_at a k)).of bit⟩))

theorem comparison_at (h : Iteration.Ladder C) (u : R.stream.pick j p x) (v : R.stream.pick i p y)
    (e : j < i) (lim : Order.IsSuccLimit (lv (R.stream.ht y))) (m : ProperPair a b R.hc (R.node x) (R.node y) (R.word) C p) :
    (comparison R.g a b c (lv i) (lv j)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,f,s⟩ := (R.scanner i j).full q
  have rp := k.trans l
  have X := R.stream.lower rp u
  have Y := R.stream.lower rp v
  have atR : ProperPair a b R.hc (R.node x) (R.node y) (R.word) C r := by
    obtain ⟨pin,agree,z⟩ := m.pins
    refine ⟨m.first,m.second,m.last,pin,?_,z⟩
    intro d hd lim n t j
    obtain ⟨x,eq,w⟩ := agree d hd lim n t j
    exact ⟨x,eq,Value.down _ rp w⟩
  obtain ⟨d,sound,locks,n,height,pass⟩ := (R.scans i j).choose_spec _ _ s r le_rfl _ _ X Y e atR
  rw [← R.height] at lim
  have lo := locks.1
  rw [(R.good y).mu.length] at lo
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

local infixr:54 " ⟹ᵇ " => implies

def directLimits (g : Data P) (a b c : O) : Value P :=
  allO ω₁ fun δ => lim δ ⟹ᵇ exO ω₁ fun d => g 10 [δ,d] ⊓
    (ladder (g 5) d ⊓ ((allO ω fun n => agree (g 14 [δ,n]) (g 23 [ω,n,ω])) ⊓ exO ω₁ fun t =>
      less t δ ⊓ allO ω₁ fun j => less j δ ⟹ᵇ less t j ⟹ᵇ comparison g a b c δ j))

def full (r : ℕ) : Grid P :=
  if r = 23 then fun args => match args with
    | [_,n,_] => Value.const P (R.word (number n) = true)
    | _ => ⊥
  else R.g r

theorem limits_at (h : Iteration.Ladder C) (p : P) (pb : p ≤ R.base) : (directLimits R.full a b c).atCond p := by
  refine all_lv.mpr fun δ => (imp_at ..).mpr ?_
  intro q qp e
  have lim := (Local.limit q δ).get e
  apply Value.regular
  intro r m
  obtain ⟨s,l,y,Y⟩ := R.stream.total δ r
  obtain ⟨u,w,t,lt,tail⟩ := R.tail (l.trans (m.trans (qp.trans pb))) lim Y
  have m := R.stream.lower w Y
  refine ⟨u,w.trans l,exO_at (lv_lt (R.stream.ht y)) ⟨(R.mu_at m _).of rfl,
    ladder_at h (lv_lt _) (R.limit lim Y) u,all_num.mpr ?_,exO_at (lv_lt t)
      ⟨(lv_ord ..).mpr lt,all_lv.mpr fun j => (imp_at ..).mpr fun v k d =>
        (imp_at ..).mpr ?_⟩⟩⟩
  · intro n
    change (agree (R.g 14 [lv δ,n]) (Value.const P (R.word (number n) = true))).atCond u
    rw [number_nat]
    exact ((R.bit_at m n).iff (Local.const u _)).of Iff.rfl
  intro z g j'
  have jd := (Local.lt v j δ).get d
  have tj := (Local.lt z t j).get j'
  refine R.local_row j fun x h' b X => ?_
  have xu := h'.trans (g.trans k)
  apply Value.regular
  intro v d
  obtain ⟨w,l,e⟩ := tail v (d.trans xu) j jd tj b (R.stream.lower d X)
  exact ⟨w,l,R.comparison_at h (R.stream.lower (l.trans d) X)
    (R.stream.lower (l.trans (d.trans xu)) m) jd (R.limit lim m) e⟩

end Line

end
end Moore.PsiBool
