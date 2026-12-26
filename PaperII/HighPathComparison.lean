import PaperII.HighPathDisplayRows

/-!
# The comparison at one late pair

Adapted from Neutral.LineScan. The scanner can use any certified
finite initial segment on a stronger cone.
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
    {w₀ : Moore.Word} (bitLocal : Local p (R.word y k) (w₀ k = true))
    (m : Check.Bit A B D k (w₀ k) (f k)) :
    (output R.g U V W (lv i) (lv j) k).atCond p := by
  obtain ⟨t,b,d,start,xy,xz,num,bit⟩ := m
  exact exO_at (natCast_lt_omega0 t) (exO_at (natCast_lt_omega0 b)
    (exO_at (natCast_lt_omega0 d) ⟨(u.starts t).of start,(u.first v t b).of xy,
      (u.first w t d).of xz,R.numbered_at u v w s k t num,
      ((Local.ltN _ d b).iff (fun q l => (R.bit_at a k q l).trans (bitLocal q l))).of bit⟩))

theorem comparison_at (h : Iteration.Ladder C) (u : R.stream.pick j p x) (v : R.stream.pick i p y)
    (e : j < i) (lim : Reading.Limit i)
    (m : Sample.Ticket C K (R.node x) (R.node y) p (R.word y)) :
    (comparison R.g a b c (lv i) (lv j)).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,k,f,s⟩ := (R.scanner i j).full q
  have rp := k.trans l
  have X := R.stream.lower rp u
  have Y := R.stream.lower rp v
  have atR : Sample.Ticket C K (R.node x) (R.node y) r (R.word y) := by
    obtain ⟨pin,W,agree,z,bits⟩ := m
    refine ⟨pin,W,?_,z,fun _ k => (bits _ k).down rp⟩
    intro d hd lim n t j
    obtain ⟨x,eq,w⟩ := agree d hd lim n t j
    exact ⟨x,eq,Value.down _ rp w⟩
  obtain ⟨d,W,sound,locks,⟨n,height,pass⟩,bits⟩ :=
    (R.scans i j).choose_spec _ _ s r le_rfl _ _ X Y e atR
  have valid := R.valid lim Y
  have first := (valid (otp (R.node y) a) (by simp [Menu.rows])).2
  have second := (valid (otp (R.node y) b) (by simp [Menu.rows])).2
  have last := (valid (otp (R.node y) c) (by simp [Menu.rows])).2
  have lim := (valid (otp (R.node y) ω₁) (by simp [Menu.rows])).2
  rw [(R.good y).mu.length,(R.good x).mu.length] at bits
  rw [Check.height_iff.mp height] at bits
  rw [(R.good y).mu.length] at lim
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
    (R.hitHeight_at h X Y e sound _ _ (R.good y).first first locks.2.1 n)
    (R.hitHeight_at h X Y e sound _ _ (R.good y).second second locks.2.2.1 n)
    (R.hitHeight_at h X Y e sound _ _ (R.good y).last last locks.2.2.2 n)
    s Y t (w₀ := W) (bits t ((Local.ltN z _ _).get lt)) (pass t ((Local.ltN z _ _).get lt))


end Screen

end Display

end
end PaperII.HighPath
