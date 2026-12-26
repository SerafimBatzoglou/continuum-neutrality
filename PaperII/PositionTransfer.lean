import CardinalProof
import PaperII.PositionAdjustment

/-! # Arithmetic transfer through the remaining forcing -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

open Preparation
open Moore.Iteration (SecondUncountable)
variable {R : Type} [Preorder R] {β : O} {F : O → K}

theorem cardinalAt_iff : Batch.CardinalAt κ p ↔ InitialAt p κ := by
  constructor
  · rintro h μ l q d ⟨G⟩
    exact h μ l q d G.bit G.single G.hits
  exact fun h μ l q d f u v => h μ l q d ⟨⟨f,u,v⟩⟩

theorem preserved (s : Preserved P κ) (p : P) : InitialAt p κ :=
  cardinalAt_iff.mp (Batch.cardinal_at s p)

theorem InitialAt.down (s : InitialAt p κ) (l : q ≤ p) : InitialAt q κ :=
  fun ν h r b => s ν h r (b.trans l)

theorem EqualSize.eq (e : EqualSize p κ μ) (h : InitialAt p κ) (k : InitialAt p μ) : κ = μ :=
  le_antisymm (le_of_not_gt fun l => h μ l p le_rfl e.2)
    (le_of_not_gt fun l => k κ l p le_rfl e.1)

theorem EqualSize.pull (π : Projection R P) {r : R}
    (e : EqualSize (π.proj r) κ μ) : EqualSize r κ μ := ⟨e.1.pull π,e.2.pull π⟩

def Keeps (π : Projection R P) (θ : K) : Prop :=
  ∀ ν ≥ θ, ∀ r, Batch.CardinalAt ν (π.proj r) → Batch.CardinalAt ν r

theorem Keeps.preserves {π : Projection R P} (k : Keeps π θ)
    (l : θ ≤ κ) (s : Preserved P κ) : Preserved R κ :=
  initial_preserved fun r => cardinalAt_iff.mp (k _ l r (Batch.cardinal_at s _))

/-- Local choice of the initial representative of the larger size
suffices to transfer a strict inequality. In particular this does
not require the fixed ground representative itself to stay initial. -/
theorem Interval.pull (s : Interval P θ κ β F) {π : Projection R P} (k : Keeps π θ) :
    Interval R θ κ β F := by
  refine ⟨s.start,fun _ => (s.endPoint _).pull π,?_,?_⟩
  · intro i j l d r c
    obtain ⟨p,e,μ,_,a,b⟩ := chooseInitial (π.proj r) (F j)
    obtain ⟨t,y,x⟩ := π.lift r p e
    have h : θ ≤ μ := le_of_not_gt fun w => s.strict 0 j (bot_le.trans_lt l) d p
      (by rw [s.start]; exact (old w.le).trans b.1)
    have f : F i < μ := lt_of_not_ge fun w => s.strict i j l d p ((old w).trans b.1)
    exact cardinalAt_iff.mp (k μ h t (cardinalAt_iff.mpr (a.down x))) _ f t le_rfl
      ((c.down y).trans ((b.2.down x).pull π))
  intro μ l d r
  obtain ⟨p,e,i,h,g⟩ := s.complete _ l d (π.proj r)
  obtain ⟨t,y,x⟩ := π.lift r p e
  exact ⟨t,y,i,h,(g.down x).pull π⟩

/-- Insert ℵ₀ and ℵ₁ below the adjusted interval. -/
def insertLow (F : O → K) (i : O) : K :=
  if i < 2 then ℵ_ i else F (i-2)

theorem insertLow_add (F : O → K) (i : O) : insertLow F (2+i) = F i := by
  have h : (2 : O) ≤ 2+i := le_self_add
  simp [insertLow,h.not_gt,Ordinal.add_sub_cancel]

theorem Interval.shift (s : Interval P θ κ β F) (c : SecondUncountable P θ) :
    Interval P ℵ₀ κ (2+β) (insertLow F) := by
  have z : insertLow F 0 = ℵ₀ := by simp [insertLow]
  have u : insertLow F 1 = ℵ₁ := by simp [insertLow]
  refine ⟨z,by rw [insertLow_add]; exact s.endPoint,?_,?_⟩
  · intro i j l d p
    by_cases h : j < 2
    · rcases Neutral.Target.two h with rfl|rfl
      · exact (not_lt_of_ge bot_le l).elim
      rcases Neutral.Target.two (l.trans one_lt_two) with rfl|rfl
      · rw [z,u]
        exact preserved c.first p _ aleph0_lt_aleph_one p le_rfl
      exact (lt_irrefl _ l).elim
    obtain ⟨b,rfl⟩ := Neutral.Target.position (not_lt.mp h)
    rw [insertLow_add]
    have e := (add_le_add_iff_left (2 : O)).mp d
    rcases lt_or_ge i 2 with a|a
    · have hi : θ ≤ F b := by
        rcases (show (0 : O) ≤ b from bot_le).eq_or_lt with rfl|g
        · exact s.start.ge
        exact le_of_not_gt fun w => s.strict 0 b g e p (by rw [s.start]; exact old w.le)
      have lo : insertLow F i < θ := by
        rcases Neutral.Target.two a with rfl|rfl
        · rw [z]; exact aleph0_lt_aleph_one.trans c.larger
        rw [u]; exact c.larger
      exact fun w => preserved c.second p _ lo p le_rfl (w.trans (old hi))
    obtain ⟨a₀,rfl⟩ := Neutral.Target.position a
    rw [insertLow_add]
    exact s.strict a₀ b ((add_lt_add_iff_left (2 : O)).mp l) e p
  intro μ h l p
  rcases h.eq_or_lt with eq|gt
  · refine ⟨p,le_rfl,0,bot_le,?_⟩
    rw [z,eq]
    exact ⟨old le_rfl,old le_rfl⟩
  rcases lt_or_ge μ θ with d|d
  · have m := aleph_one_le_iff.mpr gt
    obtain ⟨f,hf⟩ := c.collapse μ.ord
      (isRegular_aleph_one.ord_pos.trans_le (ord_le_ord.mpr m)) (ord_lt_ord.mpr d)
    refine ⟨p,le_rfl,1,one_lt_two.le.trans le_self_add,?_⟩
    rw [u]
    exact ⟨old m,⟨⟨f,fun q _ => (hf q).2.1,(hf p).2.2⟩⟩⟩
  obtain ⟨q,e,i,b,v⟩ := s.complete _ d l p
  exact ⟨q,e,2+i,add_le_add_right b 2,by rw [insertLow_add]; exact v⟩

theorem Prepared.transfer [Nonempty P] [Nonempty R] (s : Prepared P θ κ β)
    (h : θ.IsInaccessible) (π : Projection R P) (onto : Function.Surjective π.proj)
    (cc : π.QuotientCC θ) (low : SecondUncountable R θ) :
    Preserved R κ ∧ ∃ F, Interval R ℵ₀ κ (2+β) F := by
  have k : Keeps π θ := Batch.CardinalProof.result θ ⟨h.isRegular,h.aleph0_lt⟩ P R
    π onto s.regular cc
  obtain ⟨G,b⟩ := s.scale
  exact ⟨k.preserves s.high.le s.preserved,insertLow G,(b.toInterval.pull k).shift low⟩


end PaperII.Position
end
