import PaperII.CHFirstScan
/-! # Ground representatives for entries of transitive enumerations -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Cardinal
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


namespace RowCode
variable {d : I} (z : RowCode d)

def Child (j : ℕ) := {i : ℕ // ALM.link z.word i j}

theorem below (j : ℕ) (i : z.Child j) :
    ZFSet.rank (z.sets i.val) < ZFSet.rank (z.sets j) :=
  ZFSet.rank_lt_of_mem ((z.trans j _).mpr ⟨i.val,i.property,rfl⟩)

def rep (j : ℕ) : PSet.{0} := .mk (z.Child j) (fun i => rep i.val)
termination_by ZFSet.rank (z.sets j)
decreasing_by exact z.below j i

theorem rep_eq (j : ℕ) : ZFSet.mk (z.rep j) = z.sets j := by
  rw [rep]
  apply ZFSet.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    rw [ZFSet.mk_eq,ZFSet.mk_mem_iff,z.trans]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i.val,i.property,(rep_eq i.val).symm.trans (ZFSet.sound h.symm)⟩
    · rintro ⟨i,h,hh⟩
      exact ⟨⟨i,h⟩,ZFSet.exact (hh.symm.trans (rep_eq i).symm)⟩
termination_by ZFSet.rank (z.sets j)
decreasing_by
  · exact z.below j i
  · exact z.below j ⟨i,h⟩

variable [Nonempty P]

theorem rep_packed {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (j : ℕ) :
    Packed κ (bSet.check (z.rep j) : Obj P) := by
  rw [rep]
  refine Packed.of_family (P := P) inf (fun i : z.Child j => bSet.check (z.rep i.val)) ?_
    (fun i => rep_packed inf i.val)
  exact (Cardinal.mk_subtype_le _).trans (mk_nat.le.trans inf)
termination_by ZFSet.rank (z.sets j)
decreasing_by exact z.below j i
end RowCode

variable [Nonempty P]

theorem rep_same (x y : PSet.{0}) (p : P) :
    ((bSet.check x : Obj P) =ᴮ bSet.check y).atCond p ↔ ZFSet.mk x = ZFSet.mk y := by
  by_cases h : PSet.Equiv x y
  · rw [bSet.check_bv_eq_top_of_equiv h]
    exact iff_of_true trivial (ZFSet.sound h)
  rw [bSet.check_bv_eq_bot_of_not_equiv h]
  exact iff_of_false id (fun e => h (ZFSet.exact e))

theorem rep_mem (x y : PSet.{0}) (p : P) :
    ((bSet.check x : Obj P) ∈ᴮ bSet.check y).atCond p ↔ ZFSet.mk x ∈ ZFSet.mk y := by
  by_cases h : x ∈ y
  · rw [bSet.check_mem_iff.mp h]
    exact iff_of_true trivial (ZFSet.mk_mem_iff.mpr h)
  rw [bSet.not_check_mem_iff.mp h]
  exact iff_of_false id (fun e => h (ZFSet.mk_mem_iff.mp e))

theorem rep_pair (x y : PSet.{0}) :
    (bSet.check (PSet.pSet_pair x y) : Obj P) = bSet.pair (bSet.check x) (bSet.check y) := by
  show bSet.check (PSet.insert (PSet.insert x ∅) (PSet.insert (PSet.insert x (PSet.insert y ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (bSet.check x) ∅)
      (bSet.insert1 (bSet.insert1 (bSet.check x) (bSet.insert1 (bSet.check y) ∅)) ∅ : Obj P)
  rw [bSet.check_insert,bSet.check_insert,bSet.check_insert,bSet.check_insert]
  simp [bSet.check_empty_eq_empty]

namespace ReadingData
variable (R : ReadingData e)

abbrev Sample (R : ReadingData e) := {w : I × ℕ × Fiber e // ∃ z, (R.code w.1).pick w.2.2 z}

def rep (w : R.Sample) : PSet.{0} := w.property.choose.rep w.val.2.1

def value (w : R.Sample) : Obj (Fiber e) := bSet.check (R.rep w)

def pool : Obj (Fiber e) := family R.value

def rel : Obj (Fiber e) :=
  .mk (I × ℕ × R.Sample)
    (fun w => bSet.pair (ground _ (lv w.1)) (bSet.pair (ground _ w.2.1) (R.value w.2.2)))
    (fun w => (R.code w.1).holds (fun z => z.sets w.2.1 = ZFSet.mk (R.rep w.2.2)))

variable {d : I} {z : RowCode d} {p : Fiber e}

def sample (h : (R.code d).pick p z) (j : ℕ) : R.Sample := ⟨(d,j,p),z,h⟩

omit [Nonempty P] in
theorem at_sample (h : (R.code d).pick p z) (j : ℕ) :
    R.rep (R.sample h j) = z.rep j := by
  unfold rep
  rw [(R.code d).one (R.sample h j).property.choose_spec h]
  rfl

theorem has_rel (h : (R.code d).pick p z) (j : ℕ) (x : PSet.{0}) :
    Local p (bSet.pair (ground _ (lv d)) (bSet.pair (ground _ j) (bSet.check x)) ∈ᴮ R.rel)
      (z.sets j = ZFSet.mk x) := by
  intro q l
  rw [raw_member]
  constructor
  · intro m
    obtain ⟨r,k,⟨d',j',w⟩,m,t⟩ := m q le_rfl
    obtain ⟨g,f⟩ := pair_eq t
    obtain ⟨s,y⟩ := pair_eq f
    have eq : d = d' := ToType.mk.symm.injective (Subtype.ext (point_value g))
    have je : j = j' := Nat.cast_injective (R := Ordinal.{0}) (point_value s)
    subst d' j'
    exact (((R.code d).local_at h (fun z => z.sets j = ZFSet.mk (R.rep w)) _ (k.trans l)).mp m).trans
      ((rep_same x (R.rep w) r).mp y).symm
  intro m r k
  let w := R.sample h j
  have e : z.sets j = ZFSet.mk (R.rep w) := by rw [at_sample,z.rep_eq]
  exact ⟨r,le_rfl,(d,j,w),((R.code d).local_at h _ r (k.trans l)).mpr e,
    pair_of_eq (eq_refl _ _) (pair_of_eq (eq_refl _ _) ((rep_same ..).mpr (m.symm.trans e)))⟩

theorem has_pool (h : (R.code d).pick p z) (j : ℕ) (x : PSet.{0})
    (m : z.sets j = ZFSet.mk x) : (bSet.check x ∈ᴮ R.pool).atCond p :=
  (family_mem _ R.value p).mpr fun q _ =>
    ⟨q,le_rfl,R.sample h j,(rep_same _ (R.rep (R.sample h j)) _).mpr (by rw [at_sample,z.rep_eq,m])⟩

variable {κ : Cardinal.{0}}

theorem triple_size {X : Type} (h : ℵ₁ ≤ κ) (k : #X ≤ κ) :
    #(I × ℕ × X) ≤ κ := by
  have t := aleph0_lt_aleph_one.le.trans h
  have l : #I ≤ κ := by rw [Reading.I,mk_toType,card_omega]; exact h
  simp only [mk_prod,Cardinal.mk_nat,Cardinal.lift_id]
  exact (mul_le_mul' l ((mul_le_mul' t k).trans_eq (mul_eq_self t))).trans_eq (mul_eq_self t)

theorem pool_packed (h : ℵ₁ ≤ κ) (k : #(Fiber e) ≤ κ) :
    Packed κ R.pool := by
  have t := aleph0_lt_aleph_one.le.trans h
  exact Packed.of_family t R.value ((mk_subtype_le _).trans (triple_size h k))
    fun w => w.property.choose.rep_packed t _

theorem rel_packed (h : ℵ₁ ≤ κ) (k : #(Fiber e) ≤ κ) :
    Packed κ R.rel := by
  have t := aleph0_lt_aleph_one.le.trans h
  have l : #R.Sample ≤ κ := (mk_subtype_le _).trans (triple_size h k)
  refine Packed.of_members t (triple_size h l) ?_
  intro w
  change Packed κ (bSet.pair (ground _ (lv w.1)) (bSet.pair (ground _ w.2.1) (R.value w.2.2)))
  refine Packed.pair t (Packed.ground_packed t _ ?_)
    (Packed.pair t (Packed.ground_packed t _ ?_) (w.2.2.property.choose.rep_packed t _))
  · exact ((Ordinal.card_le_card (lv_lt _).le).trans_eq (card_omega 1)).trans h
  exact ((Ordinal.card_le_card (natCast_lt_omega0 _).le).trans_eq card_omega0).trans t

end ReadingData
end
end PaperII.CHFirst
