import Moore.PsiPresent

/-!
# Boolean height tests on pinned ladder rows

A pin decides a finite initial segment ending at or above the argument.
It fixes the exact height test at every natural number even though
the remaining ladder is still a name.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Moore.Reading Moore.Iteration
universe u

variable {C : Iteration.Table P}

theorem compare_at (h : Iteration.Ladder C) {d : O} (hd : d < ω₁) (lim : Order.IsSuccLimit d)
    {n : ℕ} {i : Mu} (m : (C (index hd,n,i)).atCond p) (x : O) :
    Local p (comparisons C d n x) (point i < x) := by
  have good : Order.IsSuccLimit (point (index hd)) := by rw [point_index]; exact lim
  rw [comparisons,dite_eq_left hd,number_nat]
  intro q l
  constructor
  · intro a
    obtain ⟨r,k,j,b,v⟩ := (some_at ..).mp a q le_rfl
    obtain rfl := (h _ good r).2.1 n i j (Value.down _ (k.trans l) m) b
    exact v
  exact fun t => le_iSup (fun j => C (index hd,n,j) ⊓ less (point j) x)
    i q ⟨Value.down _ l m,t⟩

theorem ladder_at (h : Iteration.Ladder C) {d : O} (hd : d < ω₁)
    (lim : Order.IsSuccLimit d) (p : P) :
    (ladder (tab (comparisons C)) d).atCond p := by
  have good : Order.IsSuccLimit (point (index hd)) := by rw [point_index]; exact lim
  refine ⟨all_num.mpr ?_,all_num.mpr fun n => all_num.mpr fun k => (imp_at ..).mpr ?_,
    all_lv.mpr fun x => (imp_at ..).mpr ?_⟩
  · intro n
    apply Value.regular
    intro q _
    obtain ⟨r,l,i,m⟩ := (some_at ..).mp ((h _ good q).1 n) q le_rfl
    have u := (points ..).mpr ((h _ good r).2.2.1 n i m)
    rw [point_index] at u
    exact ⟨r,l,(compare_at h hd lim m d).of u⟩
  · intro q _ e
    apply Value.regular
    intro r _
    obtain ⟨s,l,i,m⟩ := (some_at ..).mp ((h _ good r).1 n) r le_rfl
    obtain ⟨t,j,v,u⟩ := (some_at ..).mp ((h _ good s).1 k) s le_rfl
    have a := Value.down _ j m
    have lt := (points ..).mpr ((h _ good t).2.2.2.1 n k ((Local.ltN q n k).get e) i v a u)
    exact ⟨t,j.trans l,exO_at (point_lt v)
      ⟨(compare_at h hd lim a _).of lt,(compare_at h hd lim u _).neg.of (lt_irrefl _)⟩⟩
  · intro q _ e
    let b := index (lv_lt x)
    have bd : b < index hd := (points ..).mp (by simp only [b,point_index]; exact e)
    apply Value.regular
    intro r _
    obtain ⟨s,l,n,a⟩ := (some_at ..).mp ((h _ good r).2.2.2.2 b bd) r le_rfl
    obtain ⟨t,k,i,m⟩ := (some_at ..).mp a s le_rfl
    have no : ¬ point i.val < lv x := by
      rw [← point_index (lv_lt x)]
      exact fun u => i.property.not_gt ((points ..).mp u)
    exact ⟨t,k.trans l,exO_at (natCast_lt_omega0 n) ((compare_at h hd lim m _).neg.of no)⟩

theorem pin_at (h : Iteration.Ladder C) {m : Mark} (sound : SoundMark C p m) {d : O}
    (hd : d < ω₁) (lim : Order.IsSuccLimit d) {n : ℕ} (pin : ∃ ξ, m d n ξ) (x : O) :
    Local p (comparisons C d n x) (Mark.guess m d n < x) := by
  obtain ⟨i,eq,t⟩ := sound _ hd lim _ _ pin.choose_spec
  have e : Mark.guess m d n = point i := by simp [Mark.guess,pin,eq]
  rw [e]
  exact compare_at h hd lim t x

theorem locked_height (h : Iteration.Ladder C) {m : Mark} (sound : SoundMark C p m)
    {d x : Level} (lim : Order.IsSuccLimit (lv d)) {γ : O}
    (lock : Mark.Locked m (lv d) γ) (le : lv x ≤ γ) (n : ℕ) :
    Local p (height (tab (comparisons C)) (lv d) (lv x) n)
      (Check.Height (Check.table (Mark.guess m)) d x n) := by
  obtain ⟨k,lb,fixed⟩ := lock
  have no := not_lt.mpr (le.trans lb)
  have loc (j : ℕ) (e : j ≤ k) := pin_at h sound (lv_lt d) lim (fixed j e) (lv x)
  intro q l
  constructor
  · intro a
    obtain ⟨r,w,⟨u,v⟩|⟨_,v⟩⟩ := a q le_rfl
    · have z := w.trans l
      have low (j : ℕ) (lt : j < n) :
          (comparisons C (lv d) j (lv x)).atCond r :=
        (imp_at ..).mp (all_num.mp v j) r le_rfl ((Local.ltN r _ _).of lt)
      have nk : n ≤ k := le_of_not_gt fun lt => no ((loc k le_rfl r z).mp (low k lt))
      exact Or.inl ⟨((loc n nk).neg r z).mp u,
        fun j lt => (loc j (lt.le.trans nk) r z).mp (low j lt)⟩
    exact (no ((loc k le_rfl r (w.trans l)).mp (all_num.mp v k))).elim
  · rintro (⟨u,v⟩|⟨_,v⟩)
    · have nk : n ≤ k := le_of_not_gt fun e => no (v k e)
      have earlier := (all_num (p := q)
        (f := fun j => implies (less j n) (comparisons C (lv d) j (lv x)))).mpr
        (fun j => (imp_at ..).mpr fun r w e => by
          have lt := (Local.ltN r j n).get e
          exact (loc j (lt.le.trans nk) r (w.trans l)).mpr (v j lt))
      exact fun r w => ⟨r,le_rfl,Or.inl ⟨((loc n nk).neg r (w.trans l)).mpr u,
        Value.down _ w earlier⟩⟩
    exact (no (v k)).elim

theorem Local.leN (p : P) (i j : ℕ) : Local p (less j i)ᶜ (i ≤ j) :=
  (Local.ltN p j i).neg.cast not_lt

theorem Local.selected {f g : O → Value P} {A : Prop} (i : Level)
    (h : ∀ j, Local p (f (lv j)) (i = j)) (v : Local p (g (lv i)) A) :
    Local p (exO ω₁ (fun j => f j ⊓ g j)) A := by
  intro q l
  constructor
  · intro u
    obtain ⟨r,k,j,b,c⟩ := (some_at ..).mp u q le_rfl
    obtain rfl := (h j r (k.trans l)).mp b
    exact (v r (k.trans l)).mp c
  exact fun u => exO_at (lv_lt i) ⟨(h i q l).mpr rfl,(v q l).mpr u⟩

namespace Series
open Reading
variable {X : Type u} {a b c : O} {K : Key} {C : Iteration.Table P}
    (R : Series P X a b c K C) {i j : Level} {x y : X}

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

end Series

end
end Moore.PsiBool
