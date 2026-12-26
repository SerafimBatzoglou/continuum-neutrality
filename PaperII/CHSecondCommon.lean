import PaperII.CHSecondScan
import Neutral.Widths

/-! # One predetermined lift for each B input over every suitable tower -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

namespace Request
open Stages
variable {R : Request P} {tot : Total P} {A : Address}
  {c : Mix.Coding (R.task tot).system E} {M : ℕ → Base P E}
  (k : Towers.Chain (Stages.Good c (R.scan c)) (Gap c (R.scan c)) M)

theorem earlier (k : Towers.Chain (Stages.Good c (R.scan c)) (Gap c (R.scan c)) M)
    (m : p ∈ (k.good 0).model.bases) (n : ℕ) : p ∈ (k.good n).model.bases :=
  (k.good 0).mono (k := k.good n) (k.mono (Nat.zero_le _)) m

def tower (m : p ∈ (k.good 0).model.bases) (a : R.on p A) :
    R.Tower A (k.good 0).model.height where
  level n := (k.good n).model.height
  base n := (k.good n).model.bases
  seen n := seen (k.good n).model A
  starts := rfl
  inc := increasing k
  small := (k.good 1).model.small
  slice n := slice _ (k.good n).extra (earlier k m n) a
  middle := sees _ m ((Check.limit_iff.mpr (k.good 0).model.limit).1.choose_spec)
    (mem_insert _ _)
  first := sees _ m ((Check.limit_iff.mpr (k.good 0).model.limit).1.choose_spec)
    (.inr (mem_insert _ _))
  second := sees _ m ((Check.limit_iff.mpr (k.good 0).model.limit).1.choose_spec)
    (.inr (.inr (mem_insert _ _)))
  next := sees _ (earlier k m 1) (increasing k Nat.zero_lt_one)
    (.inr (.inr (.inr (mem_insert _ _))))

theorem tower_generic (m : p ∈ (k.good 0).model.bases) (a : R.on p A)
    (g : ∀ n, MasterAt (k.good n).model q) : (tower k m a).Generic q := by
  have l := ((k.good 1).model.level _).mpr (increasing k Nat.zero_lt_one)
  exact ⟨g 1 _ ((k.good 1).extra [Tag.lvl _] (by simpa using l) (mem_singleton _))
    (R.N.decide tot (k.good 0).model.limit),
    fun n => agrees _ (k.good n).extra (earlier k m n) a (g n)⟩

theorem common_step [Nonempty P] (c : Mix.Coding (R.task tot).system E) :
    Towers.Common (inferInstance : Preorder P) c.order (Towers.generic inferInstance) := by
  refine ⟨Stages.Good c (R.scan c),Gap c (R.scan c),often ..,suitable c _,?_⟩
  intro M k G g x z b
  have j := (k.good 0).generic g
  have xm : x ∈ (k.good 0).model.names := by rw [(k.good 0).names]; exact z
  obtain ⟨J,e,u,w⟩ := common (R := R) _ j ((k.good 0).extra [] (by simp) (mem_singleton _))
    (fun _ m _ a => tower k m a) xm b
  obtain ⟨v,d⟩ := (k.good 0).meets e
  refine ⟨J,v,d,u,?_⟩
  intro r l h
  refine w r l fun _ i _ a => tower_generic k (j.sub i) a ?_
  rintro (_|n)
  · exact master_of_lower j l
  exact (k.good _).master (h n)
end Request

end Filter

end
end PaperII.CHSecond
