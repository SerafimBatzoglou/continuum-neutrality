import PaperII.CHFirstSetup
import PaperII.CHFirstTotal
import PaperII.CHFirstAnswer

/-! # The first single-step theorem at the literal A matrix

A genuine prior requires only prefix totality. The new order records
its mixed-name representation, ordinary proper lift, tower semigenericity
and common lifts. The label for the empty condition and the projection
law are the ones used by the long iteration itself.
-/
namespace PaperII.CHFirst
open Moore Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {θ : Long.K} (s : Source θ Measurable)

def represented {P E : Type} (O : Preorder P) (F : Preorder (P × Option E)) :=
  ∃ (X : Type) (H : @Mix.System _ X O)
    (c : @Mix.Coding _ _ O H E), F = @Mix.Coding.order _ _ _ O H c

def tests : Aside.Tests (Aside.Labels s) where
  genuineTotal i O := @Total (Past (Aside.Labels s) i) O
  semi i O F := represented O F ∧ HighPath.Lift O F ∧ semi s i O F
  complete := complete s

theorem size {P : Type} (i : Stage θ) (h : #P < (s.line i).a) :
    #(P × Option (Aside.Labels s i)) < θ := by
  have inf := s.inaccessible.aleph0_lt.le
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_option]
  exact mul_lt_of_lt inf (h.trans ((s.line i).ab.trans ((s.line i).bc.trans (s.line i).small)))
    (add_lt_of_lt inf (s.bounded s.line i) (one_le_aleph0.trans_lt s.inaccessible.aleph0_lt))

theorem single : Aside.Single s ACode.a (tests s) := by
  constructor
  intro i O h top sm _ u _ _
  let _ := O
  have t : Total (Past (Aside.Labels s) i) := h
  have l := s.large _ (s.line i).ma
  have co := sm.trans_eq ((cof_toType _).trans l.isRegular.cof_ord).symm
  let k := stage_cuts s (s.line i)
  let T := (Input.readInput u).task k
  obtain ⟨e,w,b⟩ := stage_order s i T sm
  refine ⟨e.order,w,⟨⟨_,T.system,e,rfl⟩,proper_lift e t co,semi_at s i e t sm⟩,
    common e (mark s i) t co,b,?_⟩
  exact answer (Aside.big s) top (ord_lt_ord.mpr (s.line i).small) u e
    (size s i sm) t (total_fiber e t co)

end
end PaperII.CHFirst
