import Neutral.EvalValid
namespace Neutral.EvalSyntax
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Moore.Bounded.Test Continuum.FiniteHeight Ordinal
noncomputable section

theorem ladder_eq {C : LadderTable} {t : H} (e : tableOf t = table C) (i : I) (n : ℕ) (j : I) :
    (∀ k : I, tableOf t i n k ↔ j < k) ↔ C i.toOrd.val n = j.toOrd.val := by
  simp only [e,table]
  constructor
  · intro h
    apply le_antisymm
    · have a := (Cardinal.isSuccLimit_omega 1).succ_lt j.toOrd.property
      have l : j < index (Order.succ j.toOrd.val) :=
        Ordinal.ToType.mk.symm.lt_iff_lt.mp ((Order.lt_succ j.toOrd.val).trans_eq (index_val a).symm)
      exact Order.lt_succ_iff.mp (((h _).mpr l).trans_eq (index_val a))
    · exact le_of_not_gt fun l => lt_irrefl j ((h _).mp l)
  · intro h k
    rw [h]
    exact Ordinal.ToType.mk.symm.lt_iff_lt

def xleaf : Bounded.Test := exN 41 (exN 42 (.and xt (exI 45 (.and (label 25 41 45)
  (.and (.lt 45 24) (Pred.cell 6 45 42))))))
def cleaf : Bounded.Test := exN 41 (exN 42 (exN 43 (.and ct
  (exI 45 (exI 46 (.and (label 25 41 45) (.and (label 25 43 46)
    (allI 47 (.iff (look 45 42 47) (.lt 46 47))))))))))
def leaf : Bounded.Test := .or (bit 31 40 30) (.or xleaf cleaf)
def truth : Bounded.Test := allN 40 (.iff (readBit 27 40) (.and (.neg leaf)
  (.neg (exN 41 (.and (bit 32 40 41) (readBit 27 41))))))
def roots : Bounded.Test := allN 42 (allN 43 (.imp (Moore.Arithmetic.add 42 42 43)
  (.iff (Pred.cell 6 24 42) (readBit 27 43))))

variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (tags : Tags v) (p : Pairs (v 28)) {δ : I} (hd : v 24 = val δ)
  {w : ℕ → I} (h : Names (v 25) w) {C : LadderTable} (e : tableOf (v 5) = table C)

include hm ho tags p hd h e in
set_option maxHeartbeats 1750000 in
theorem truth_ok :
    truth.eval v ↔ Code.Truth C (past (Pred.data (v 6)) δ) (DirectSyntax.real (v 23))
      w (DirectSyntax.real (v 27)) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := tags
  unfold Names at h
  unfold Pairs at p
  simp [truth,leaf,xleaf,cleaf,xt,ct,bit,pair,readBit,Pred.cell,label,look,
    allN,allI,exN,exI,Bounded.Test.eval,Function.update,hm,ho,hd,h0,h1,h2,h3,h4,al,an,el,en,
    val_lt,lab_ok,slot_bit,Moore.Arithmetic.has_iff,p,h,Code.Truth,Code.Leaf,past,
    Code.xTest,Code.cTest,Code.bit,look_ok,ladder_eq e,Pred.data_true]

include ho hd in
theorem roots_ok (a : Moore.Arithmetic.Valid v) :
    roots.eval v ↔ ∀ k, Pred.data (v 6) δ k = DirectSyntax.real (v 27) (2*k) := by
  simp [roots,readBit,Pred.cell,Moore.Arithmetic.add,allN,Bounded.Test.eval,Function.update,
    ho,hd,an,slot_bit,Moore.Arithmetic.has_iff,(Check.Arithmetic.laws_iff.mp a).1,
    look_ok,Pred.data_true,two_mul]

end
end Neutral.EvalSyntax
