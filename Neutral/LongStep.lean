import Neutral.LongChain
import Neutral.CHEffects
/-! Propagate the surjection produced at a stage to every later
prefix and to the final order. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Moore.Iteration Value ListStep.Prefix
variable {P Q I X Y : Type} [Preorder P] [Preorder Q]

theorem shrink [Nonempty Y] (h : Surjects P I X) (l : #Y ≤ #X) :
    Surjects P I Y := by
  obtain ⟨e⟩ := (le_def _ _).mp l
  obtain ⟨f,g⟩ := h
  apply from_partial (Classical.arbitrary Y) (fun i y p => (f i (e y)).atCond p)
  · exact fun i y _ _ t => (f i (e y)).down t
  · exact fun i _ _ p u v => e.injective ((g p).2.1 i _ _ u v)
  exact fun p y => (some_at ..).mp ((g p).2.2 (e y)) p le_rfl

theorem carry_surj (π : Projection Q P) (h : Surjects P I X) : Surjects Q I X := by
  obtain ⟨f,g⟩ := h
  refine ⟨fun i y => BooleanTest.pull π (f i y),fun p => ?_⟩
  obtain ⟨a,b,c⟩ := g (π.proj p)
  refine ⟨fun i => ?_,b,fun y => ?_⟩
  · rw [← BooleanTest.pull_join]
    exact a i
  rw [← BooleanTest.pull_join]
  exact c y

namespace Run
variable {W : Run L} {i j : Stage θ}

def project (v : W.Valid) (h : j < i) :
    @Projection (Past L i) (Next L j) (W.before i) (W j) := by
  let _ := W.before i
  let _ := W j
  exact {
    proj p := p.view j
    mono _ _ l := l _ h
    lift p q l := by
      let r := Plan.splice p.send q
      have a : p.send.view j = p.view j := rfl
      have e : (r.cut i).view j = q := (Plan.earlier _ h).trans (Plan.at_splice _ q)
      have b : (W j).le q (p.send.view j) := by rwa [a]
      have d := cut_le (splice_le v _ _ b) i
      rw [Plan.restore] at d
      exact ⟨_,d,e.le⟩ }

def Drops (W : Run L) :=
  ∀ j, 0 < j.toOrd.val → @Surjects (Next L j) (W j) (Index ℵ₁) j.toOrd.val.ToType

theorem earlier (v : W.Valid) (d : W.Drops) (h : j < i) (p : 0 < j.toOrd.val) :
    @Surjects (Past L i) (W.before i) (Index ℵ₁) j.toOrd.val.ToType := by
  let _ := W.before i
  let _ := W j
  exact carry_surj (project v h) (d j p)

theorem drops (v : W.Valid) (d : W.Drops) (α : Ordinal.{0})
    (p : 0 < α) (l : α < θ.ord) :
    @Surjects (Whole L) W.last (Index ℵ₁) α.ToType := by
  let j : Stage θ := Ordinal.ToType.mk ⟨α,l⟩
  have e : j.toOrd.val = α := by simp [j,Ordinal.ToType.toOrd]
  let _ := W.last
  let _ := W j
  rw [← e]
  exact carry_surj (stepCut v j).map (d j (p.trans_eq e.symm))

end Run
end
end Neutral.Long
