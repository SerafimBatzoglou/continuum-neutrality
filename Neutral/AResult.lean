import Neutral.ABuild
import Neutral.FixedPair
/-! The A-side iteration on one order with a calibrated endpoint.
ALM supplies the properness rules and one instance, not the
cardinal calibration or the final scheduling. -/
namespace Neutral.Long.Aside
open Moore Continuum Cardinal Set ListStep.Prefix
open Moore.Iteration (Surjects)
open scoped Classical
noncomputable section
variable {θ : K} {M : K → Prop} {L : Book θ}

variable {s : Source θ M} {a : Logic.Claim} {t : Tests (Labels s)}

theorem endpoint (pr : Preservation t) (r : Single s a t) :
    @CHDom.Frame (Whole (Labels s)) (order s a t).last θ := by
  let _ := (order s a t).last
  exact frame (valid pr r) (drops pr r) s.inaccessible (s.bounded _)
    (CH.traces (total pr r).total)

theorem serves (pr : Preservation t) (r : Single s a t)
    (x : Question θ a (Whole (Labels s))) :
    let _ := (order s a t).last
    Answer (big s) a (Plan.blank (Labels s) Set.univ) (tuple x) := by
  obtain ⟨i,h⟩ := late_enough s.inaccessible x
  have y : Bounded (Labels s) := s.bounded _
  have z := qsize s.inaccessible (y.whole s.inaccessible) a
  obtain ⟨j,l,e⟩ := later s.inaccessible z x i
  obtain ⟨m,u⟩ := h j l
  exact answered (valid pr r) _ x m
    ((works (advances pr r) j).2.2 x e (u _ (valid pr r) (drops pr r)))

theorem literal (pr : Preservation t) (r : Single s a t) :
    let _ := (order s a t).last
    Boolean.Forces (Whole (Labels s)) a := by
  let _ := (order s a t).last
  apply claim s.inaccessible (endpoint pr r)
  exact fun x => ⟨_,Run.high (valid pr r),serves pr r x⟩

theorem result (pr : Preservation t) (r : Single s a t) (ch : (𝔠 : K) = ℵ₁) :
    let _ := (order s a t).last
    let P := Whole (Labels s)
    #P ≤ θ ∧ TotalProper P ∧ CHDom.Frame P θ ∧ Target.Effects P θ ∧
      Boolean.Forces P a ∧ Realizes P (Logic.first a) ℵ₁ := by
  let _ := (order s a t).last
  obtain ⟨m,n⟩ := firstCH s.inaccessible (endpoint pr r) (total pr r) ch (literal pr r)
  exact ⟨(s.bounded s.line).whole s.inaccessible,total pr r,endpoint pr r,m,literal pr r,n⟩

end
end Neutral.Long.Aside
