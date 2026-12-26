import Neutral.Closure

/-! Only the restriction of a writer below its length is part of the
forcing information. Removing the unused tail produces a small dense
presentation, including in a CH model. -/
namespace Neutral.ListStep
open Moore Moore.Reading Set Cardinal
open scoped Classical
noncomputable section

variable {C : LadderTable} {g : GoodLadder C} {X : Stream}

def clean (p : Condition g X) : Condition g X where
  top := p.top
  words i := if i < p.top then p.words i else piece (fun _ => false) 0
  valid := by
    intro δ d h
    apply same_tail _ (p.valid δ d h)
    exact ⟨0,fun k _ => ite_eq_left (((points C g h).low k).trans_le d)⟩

theorem equiv_clean (p : Condition g X) : clean p ≤ p ∧ p ≤ clean p :=
  ⟨⟨le_rfl,fun _ h => ite_eq_left h⟩,⟨le_rfl,fun _ h => (ite_eq_left h).symm⟩⟩

abbrev Short (g : GoodLadder C) (X : Stream) := ↥(range (clean (g := g) (X := X)))

def normalize (p : Condition g X) : Short g X := ⟨clean p,mem_range_self _⟩

theorem small_dense (p : Condition g X) : ∃ q : Short g X, q.val ≤ p :=
  ⟨normalize p,(equiv_clean _).1⟩

theorem normalize_le {p q : Condition g X} : normalize p ≤ normalize q ↔ p ≤ q :=
  ⟨fun h => (equiv_clean p).2.trans (le_trans h (equiv_clean q).1),
    fun h => (equiv_clean p).1.trans (h.trans (equiv_clean q).2)⟩

abbrev Slice := Σ i : I, Iio i → Piece

def restrict (p : Condition g X) : Slice := ⟨p.top,fun j => p.words j.val⟩

theorem separate {p q : Condition g X} (e : restrict p = restrict q) : clean p = clean q := by
  obtain ⟨i,f,u⟩ := p
  obtain ⟨j,h,v⟩ := q
  obtain ⟨rfl,m⟩ := Sigma.mk.inj e
  have a := eq_of_heq m
  have w : (fun k => if k < i then f k else piece (fun _ => false) 0) =
      (fun k => if k < i then h k else piece (fun _ => false) 0) := by
    funext k
    split
    · rename_i b
      exact congrFun a ⟨k,b⟩
    rfl
  simp only [clean,w]

theorem size (g : GoodLadder C) (X : Stream) : #(Short g X) ≤ 𝔠 := by
  have inj : Function.Injective (fun p : Short g X => restrict p.val) := by
    rintro ⟨_,⟨p,rfl⟩⟩ ⟨_,⟨q,rfl⟩⟩ e
    have r (p : Condition g X) : restrict (clean p) = restrict p := by
      refine Sigma.ext ?_ ?_
      · rfl
      exact heq_of_eq (funext fun k => ite_eq_left k.property)
    exact Subtype.ext (separate ((r p).symm.trans (e.trans (r q))))
  apply (mk_le_of_injective inj).trans
  have sm (i : I) : #(Iio i → Piece) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,← aleph0_power_aleph0]
    exact (power_le_power_right (mk_le_aleph0_iff.mpr inferInstance)).trans
      (power_le_power_left aleph0_ne_zero
        (mk_le_aleph0_iff.mpr (Branches.initial_countable _).to_subtype))
  rw [Slice,mk_sigma]
  apply (sum_le_sum _ (fun _ => 𝔠) sm).trans
  rw [sum_const,lift_id,lift_id,Branches.level_card]
  exact (mul_le_mul' aleph_one_le_continuum le_rfl).trans_eq (mul_eq_self aleph0_le_continuum)

theorem ch_size (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (g : GoodLadder C) (X : Stream) :
    #(Short g X) ≤ ℵ₁ := (size g X).trans_eq ch

end
end Neutral.ListStep
