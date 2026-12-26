import Moore.PsiFiltration

/-!
# The key presentation at each selected row
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
universe u
open Reading.Check.Arithmetic

theorem obj_nat (n : ℕ) : obj n = Bounded.Test.num n := by
  have h := (obj_mOrd (Tuple.nat n)).trans (Ranks.atM_nat n)
  rwa [mOrd_nat] at h

theorem zero_local (p : P) (n : ℕ) : Local p (natZero n) (Zero n) :=
  Local.allN fun i => (Local.ltN p i n).neg

theorem next_local (p : P) (m n : ℕ) : Local p (natNext m n) (Next m n) :=
  (Local.ltN p m n).and (Local.allN fun _ => (Local.ltN _ _ _).imp (Local.ltN _ _ _).neg)

namespace Series
open Reading
variable {X : Type u} {a b c : O} {K : Key} {C : Iteration.Table P}
    (R : Series P X a b c K C) {i j : Level} {x y : X}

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

theorem key_at (j : Level) (p : P) : Local p (R.g 7 [lv j]) (j ∈ K) := by
  change Local p (Value.const P (lev (lv j) ∈ K)) _
  rw [lev_lv]
  exact Local.const _ _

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
    refine ((R.key_at _ q).iff (Local.exN (F := fun t =>
      2 * n + 1 = t ∧ R.word x t = true) ?_)).of ?_
    · exact fun t => (R.odd_at n t q).and ((R.bit_at s t).down l)
    simpa using key n

end Series

end
end Moore.PsiBool
