import PaperII.CHSecondSyntax
import Neutral.Widths

/-! # The selected diagram satisfies the coding tests -/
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

variable {A : Address} {f : UBool.WriterName P} {Z : Answers P A} {D : Diagram A δ}
open Check

open Moore.Reading.Check.Arithmetic
local notation "G" => tables X f Z

theorem word_at (h : (Z δ).pick p D) (n : ℕ) :
    Local p (DBool.cell G 22 (lv δ) n) (D.real n = true) :=
  UBool.column_at (X := X) (f := f) (Z := words Z) ⟨D,h,rfl⟩ n

theorem query_at (h : (Z δ).pick p D) (i n : ℕ) :
    Local p (query G (lv δ) i n) (D.real (Nat.pair i n) = true) := by
  apply Local.cast (Local.exN fun j =>
    ((arithmetic (X := X) (f := f) (Z := Z) p).paired i n j).and (word_at (X := X) (f := f) h j))
  simp

theorem even_at (h : (Z δ).pick p D) (i n : ℕ) :
    Local p (evenBit G (lv δ) i n) (D.x i < D.x n) := by
  apply Local.cast (Local.exN fun k =>
    ((arithmetic (X := X) (f := f) (Z := Z) p).add n n k).and (query_at (X := X) (f := f) h i k))
  simp [D.lt i n]

theorem odd_at (h : (Z δ).pick p D) (i n : ℕ) :
    Local p (oddBit G (lv δ) i n) (D.x i ∈ D.rows n) := by
  apply Local.cast (Local.exN fun k =>
    ((arithmetic (X := X) (f := f) (Z := Z) p).add n n k).and
      (Local.exN fun l => (next_local p k l).and (query_at (X := X) (f := f) h i l)))
  simp [next_iff,D.row i n]

theorem names (h : (Z δ).pick p D) (n : ℕ) {y : PsiBool.O} (e : grd A.c (D.x n) = y) :
    (named G A.c (lv δ) n y).atCond p := by
  refine (allO_at ..).mpr fun x => (imp_at ..).mpr ?_
  intro q l u
  obtain rfl := (point_at (X := X) (f := f) h n x q l).mp u
  exact e

theorem constants_at (h : (Z δ).pick p D) :
    (constants G A.a A.b A.c (lv δ)).atCond p := by
  refine exO_at (natCast_lt_omega0 0) ⟨(zero_local _ _).of (zero_iff.mpr rfl),
    exO_at (natCast_lt_omega0 1) ⟨(next_local _ _ _).of (next_iff.mpr rfl),
    exO_at (natCast_lt_omega0 2) ⟨(next_local _ _ _).of (next_iff.mpr rfl),
      names h _ ?_,names h _ ?_,names h _ ?_⟩⟩⟩
  · rw [D.zero,A.middle_eq]
  · rw [D.one,A.first_eq]
  · rw [D.two,A.second_eq]

theorem order_at (h : (Z δ).pick p D) : (orderBits G A.c (lv δ)).atCond p := by
  refine all_num.mpr fun i => all_num.mpr fun n => (allO_at ..).mpr fun x =>
    (allO_at ..).mpr fun y => (imp_at ..).mpr fun q l k => (imp_at ..).mpr fun r b t => ?_
  have u := (point_at (X := X) (f := f) h i x q l).mp k
  have v := (point_at (X := X) (f := f) h n y r (b.trans l)).mp t
  subst x
  subst y
  exact ((Local.const r (grd A.c (D.x i) < grd A.c (D.x n))).iff
    ((even_at (X := X) (f := f) h i n).down (b.trans l))).of ToType.mk.symm.lt_iff_lt

theorem member_at (h : (Z δ).pick p D) (e : D.Realizes X p) :
    (memberBits G A.c (lv δ)).atCond p := by
  refine all_num.mpr fun i => all_num.mpr fun n => (allO_at ..).mpr fun x =>
    all_lv.mpr fun y => (imp_at ..).mpr fun q l k => (imp_at ..).mpr fun r b t => ?_
  have u := (point_at (X := X) (f := f) h i x q l).mp k
  have v := (index_at (X := X) (f := f) h n y r (b.trans l)).mp t
  subst x
  subst y
  exact Value.down _ (b.trans l)
    (((e.2 n _).iff (odd_at (X := X) (f := f) h i n)).of Iff.rfl)

end Filter

end
end PaperII.CHSecond
