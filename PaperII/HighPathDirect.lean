import PaperII.HighPathWriteKey
import Neutral.DCode

/-!
# A direct reading of a Boolean real

The word in the 23rd slot is the same at every node. Its bits
may be arbitrary Boolean values.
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

open Neutral DBool
variable (r : ℕ → Value P) {D : Data P}

def full (i : ℕ) : Grid P :=
  if i = 23 then fun args => match args with
    | [_,n,_] => r (number n)
    | _ => ⊥
  else R.g i

theorem direct_at (h : Iteration.Ladder C)
    (good : ∀ x, R.word x = r) (p : P) :
    (Line.directLimits (R.full r) a b c).atCond p := by
  refine all_lv.mpr fun δ => (imp_at ..).mpr ?_
  intro q _ e
  have lim := (Local.limit q δ).get e
  apply Value.regular
  intro q' _
  obtain ⟨s,l,y,Y⟩ := R.stream.total δ q'
  obtain ⟨u,w,t,lt,tail⟩ := R.tail lim Y
  have m := R.stream.lower w Y
  have hy := R.limit lim m
  refine ⟨u,w.trans l,exO_at (lv_lt (R.stream.ht y)) ⟨(R.mu_at m _).of rfl,
    ladder_at h (lv_lt _) hy u,all_num.mpr ?_,exO_at (lv_lt t)
      ⟨(lv_ord ..).mpr lt,all_lv.mpr fun j => (imp_at ..).mpr fun v k d =>
        (imp_at ..).mpr ?_⟩⟩⟩
  · intro n
    change (agree (R.g 14 [lv δ,n]) (r (number n))).atCond u
    rw [number_nat,← good y]
    have b := R.bit_at m n
    exact ⟨(imp_at ..).mpr fun _ l => (b _ l).mp,(imp_at ..).mpr fun _ l => (b _ l).mpr⟩
  intro z g j'
  have jd := (Local.lt v j δ).get d
  have tj := (Local.lt z t j).get j'
  refine R.local_row j fun x h' b X => ?_
  have xu := h'.trans (g.trans k)
  apply Value.regular
  intro v d
  obtain ⟨w,l,e⟩ := tail v (d.trans xu) j jd tj b (R.stream.lower d X)
  exact ⟨w,l,R.comparison_at h (R.stream.lower (l.trans d) X)
    (R.stream.lower (l.trans (d.trans xu)) m) jd lim e⟩

set_option maxRecDepth 4800
set_option maxHeartbeats 3500000
theorem stable (s : CutsAt p D C) :
    Stable p (Line.directLimits (adjust (R.full r) D) a b c) (Line.directLimits (R.full r) a b c) := by
  have e : Match p (adjust (R.full r) D) (R.full r) :=
    ⟨s,fun _ _ => Stable.refl _ _,fun i h _ => ite_eq_right h⟩
  exact e.eval (t := DirectSyntax.limits) (v := values a b c)
    (d := fun _ => 2) (by rfl) ⟨rfl,rfl,by simp,by simp⟩

set_option maxHeartbeats 2400000 in
theorem reading (h : Iteration.Ladder C) (s : CutsAt p D C) (good : ∀ x, R.word x = r)
    (ha : ω₁ < a) (ab : a < b) (bc : b < c) (Z : Data P) (t : Tags) (δ : O) :
    (eval (fill D (fields (R.full r) Z)) (nums t a b c δ) DirectSyntax.reading).atCond p := by
  have e := (R.stable r s _ le_rfl).mpr (R.direct_at r h good p)
  exact ⟨⟨trivial,trivial,trivial,ha,ab,bc⟩,R.filtration_at p,e⟩

end Screen

end Display

end
end PaperII.HighPath
