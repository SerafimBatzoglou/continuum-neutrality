import Neutral.EvalBase
namespace Neutral.EvalSyntax
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Moore.Bounded.Test Continuum.FiniteHeight Ordinal
noncomputable section

def collapses : Bounded.Test := allN 40 (allI 45 (allI 46
  (.imp (label 25 40 46) (.iff (.lt 45 46) (exN 41 (.and (bit 30 40 41) (label 25 41 45)))))))

def decreases : Bounded.Test := allN 40 (allN 41 (.imp (bit 32 40 41)
  (allI 45 (allI 46 (.imp (label 26 40 45) (.imp (label 26 41 46) (.lt 46 45)))))))

def pastOnly : Bounded.Test := allN 40 (allN 41 (allN 42 (.imp xt
  (allI 45 (.imp (label 25 41 45) (.lt 45 24))))))

def limits : Bounded.Test := allN 40 (allN 41 (allN 42 (allN 43 (.imp ct
  (allI 45 (.imp (label 25 41 45) (lim 45)))))))

def valid : Bounded.Test := .and collapses (.and decreases (.and pastOnly limits))

variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (tags : Tags v) (p : Pairs (v 28)) {δ : I} (hd : v 24 = val δ)
  {w ρ : ℕ → I} (h : Names (v 25) w) (g : Names (v 26) ρ)

include hm ho tags p hd h g in
set_option maxHeartbeats 1500000 in
theorem valid_ok :
    valid.eval v ↔ Code.Valid (DirectSyntax.real (v 23)) δ w ρ := by
  obtain ⟨h0,_,h2,h3,h4⟩ := tags
  unfold Names at h g
  unfold Pairs at p
  simp [valid,collapses,decreases,pastOnly,limits,xt,ct,bit,pair,readBit,Pred.cell,label,lim,
    allN,allI,exN,exI,Bounded.Test.eval,Function.update,hm,ho,hd,h0,h2,h3,h4,al,an,el,en,
    val_lt,lab_ok,slot_bit,Moore.Arithmetic.has_iff,p,h,g,Code.Valid,Code.Collapse,
    Code.xTest,Code.cTest,Code.bit,← limit_iff,Limit]

end
end Neutral.EvalSyntax
