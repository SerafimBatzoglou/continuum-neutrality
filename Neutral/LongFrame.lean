import Neutral.LongStep
import Neutral.LongBook
/-! The common endpoint and size computation. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Moore.Iteration Value

theorem frame {W : Run L} (v : W.Valid) (d : W.Drops) (h : θ.IsInaccessible)
    (s : Bounded L) (tr : @Local.Traces (Whole L) W.last) :
    @CHDom.Frame (Whole L) W.last θ := by
  let _ := W.last
  have cc := Run.chain v h s
  let P := Whole L
  have a : StationaryName.RegularIn ℵ₁ P := by
    intro α l p f tot one co
    have cf := aleph0_lt_aleph_one.trans_eq (isRegular_aleph_one.cof_ord.symm)
    apply Target.trace_lower tr cf α l f p ⟨tot,one⟩
    intro x q k
    obtain ⟨r,m,i,g⟩ := (some_at ..).mp (co x) q k
    obtain ⟨s,v,y,b⟩ := (some_at ..).mp g r le_rfl
    exact ⟨s,v.trans m,i,y.val,y.property,b⟩
  have b := reg_of_cc h.isRegular h.aleph0_lt le_rfl cc
  refine ⟨cc,(Iteration.Ground.Prepared.of_inaccessible h).large,preserved_of_regular a,a,preserved_of_regular b,b,Run.drops v d⟩

end
end Neutral.Long
