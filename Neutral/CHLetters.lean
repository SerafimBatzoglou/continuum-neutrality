import Neutral.CHGlobal
/-! Coding a list step by the fixed alphabet. There are enough letters
for all Boolean fragment names at the current prefix. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]

theorem part_count (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : #Part ≤ ℵ₁ := by
  let f (s : Part) : Σ i : I, Iio i → Piece := ⟨s.top,s.value⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨rfl,t⟩ := Sigma.mk.inj e
    have z : x = y := eq_of_heq t
    rw [z]
  apply (mk_le_of_injective inj).trans
  have sm (i : I) : #(Iio i → Piece) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,← aleph0_power_aleph0]
    exact (power_le_power_right (mk_le_aleph0_iff.mpr inferInstance)).trans
      (power_le_power_left aleph0_ne_zero
        (mk_le_aleph0_iff.mpr (Branches.initial_countable _).to_subtype))
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => 𝔠) sm).trans
  rw [sum_const,lift_id,lift_id,Branches.level_card,ch,mul_eq_self aleph0_lt_aleph_one.le]

namespace Global
variable {N : Input P}

theorem size (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (h : (2 : Cardinal.{0}) ^ ℵ₁ = two)
    (s : #P ≤ two) (c : ChainCondition two P) (N : Input P) : #(Global N) ≤ two := by
  have inj : Function.Injective (name (N := N)) := by
    rintro ⟨x,_,_,_⟩ ⟨y,_,_,_⟩ e
    cases e
    rfl
  exact (mk_le_of_injective inj).trans (Moore.Iteration.names_bound
    (aleph0_lt_aleph_one.trans hi).le le_rfl (power h) s c ((part_count ch).trans_lt hi))

def value (N : Input P) : Letter → Global N
  | none => weakest N
  | some i => (book (Global N) i).getD (weakest N)

def display (N : Input P) (x : P × Letter) : Full N := (value N x.2).localize x.1
abbrev order (N : Input P) := Preorder.lift (display N)

theorem law (N : Input P) : Law (inferInstance : Preorder P) (order N) where
  base l := l.1
  empty := by
    intro x p k
    refine ⟨k,?_⟩
    intro q _ s t _ e
    have eq : zeroPart = t := e
    subst t
    exact ⟨minIndex _,fun i h => ((minIndex i).not_gt h).elim⟩
  same := by
    intro p q l a
    refine ⟨l,?_⟩
    intro r _ s t u v
    exact ((value N a).single r s t u v).le

theorem cover (en : #(Global N) ≤ two) (x : Full N) :
    ∃ a, display N (x.base,a) ≤ x ∧ x ≤ display N (x.base,a) := by
  obtain ⟨i,t⟩ := booked en (complete x)
  have e : display N (x.base,some i) = (complete x).localize x.base := by
    simp [display,value,t]
  refine ⟨some i,?_⟩
  rw [e]
  exact ⟨⟨le_rfl,fun p l s t a b => (x.single _ l s t ((matchBase x l s).mp a) b).le⟩,
    ⟨le_rfl,fun p l s t a b => (x.single _ l s t a ((matchBase x l t).mp b)).le⟩⟩

def projection (en : #(Global N) ≤ two) :
    @Projection (P × Letter) (Full N) (order N) inferInstance := by
  letI := order N
  exact {
    proj := display N
    mono := fun {_ _} h => h
    lift := by
      intro p x l
      obtain ⟨a,m,_⟩ := cover en x
      exact ⟨(x.base,a),m.trans l,m⟩ }

end Global
end
end Neutral.CH
