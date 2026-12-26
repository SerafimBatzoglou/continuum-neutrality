import PaperII.CHSecondBits
import Neutral.Widths

/-! # A diagram gives every required row and word -/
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

local notation "G" => tables X f Z

set_option maxHeartbeats 1100000 in
theorem numbers_at (h : (Z δ).pick p D) (e : D.Realizes X p)
    {d : I} (u : δ < d) (v : (X 10 [lv D.ν,lv d]).atCond p) :
    (numbers G A.a A.b A.c (lv δ) (lv D.ν)).atCond p := by
  have name := index_at (X := X) (f := f) h
  have mark := point_at (X := X) (f := f) h
  refine ⟨(Local.limit p _).of (Moore.Reading.Check.limit_iff.mpr D.lim),
    exO_at (lv_lt d) ⟨v,(lv_ord ..).mpr u⟩,
    ?_,?_,?_,?_,?_,?_,?_,constants_at h,order_at h,member_at h e⟩
  · refine all_num.mpr fun n => exO_at (lv_lt (D.seq.seq n)) ⟨(name n _).of rfl,
      all_lv.mpr fun j => (imp_at ..).mpr ?_⟩
    exact fun q l b => congrArg lv ((name n j q l).mp b).symm
  · refine all_num.mpr fun n => exO_at (D.x n).toOrd.property ⟨(mark n _).of rfl,
      (allO_at ..).mpr fun x => (imp_at ..).mpr ?_⟩
    exact fun q l b => congrArg (grd A.c) ((mark n x q l).mp b).symm
  · exact all_num.mpr fun n => all_lv.mpr fun j => ((name n j).imp (Local.lt p _ _)).of
      fun z => z ▸ D.seq.low n
  · refine all_num.mpr fun i => all_num.mpr fun n => (imp_at ..).mpr fun q l k =>
      all_lv.mpr fun j => all_lv.mpr fun m => (imp_at ..).mpr fun r a z =>
        (imp_at ..).mpr fun t g w => ?_
    have x := (name i j r (a.trans l)).mp z
    have y := (name n m t (g.trans (a.trans l))).mp w
    exact (lv_ord ..).mpr (x ▸ y ▸ D.seq.inc ((Local.ltN q i n).get k))
  · refine all_lv.mpr fun i => (imp_at ..).mpr fun q l b => ?_
    obtain ⟨n,c⟩ := D.seq.high i ((lv_ord ..).mp b)
    exact exO_at (natCast_lt_omega0 n) (exO_at (lv_lt (D.seq.seq n))
      ⟨(name _ _ q l).mpr rfl,(lv_ord ..).mpr c⟩)
  · refine (allO_at ..).mpr fun x => (imp_at ..).mpr fun q l b => ?_
    obtain ⟨n,rfl⟩ := (show x ∈ range D.x from D.full ▸ (e.1 x q l).mp b)
    exact exO_at (natCast_lt_omega0 n) ((mark _ _ q l).mpr rfl)
  · refine all_num.mpr fun n => (allO_at ..).mpr fun x => (imp_at ..).mpr fun q l b => ?_
    exact (e.1 x q l).mpr (D.full.symm ▸ (show x ∈ range D.x from ⟨n,(mark _ _ q l).mp b⟩))


def Picked (X : Data P) (p : P) (y : Row δ) :=
  ∀ n : ℕ, ∀ j : I, Local p (DBool.entry X (lv δ) n (lv j)) (y.1.seq n = j)

theorem along_at {y : Row δ} {w : Writer} (e : Picked X q y)
    (d : ∀ n, (f (y.1.seq n)).pick q (w (y.1.seq n)))
    {t : ℕ} {U : PsiBool.O → PsiBool.O → Value P}
    (a : ∀ n ≥ t, (U (lv (y.1.seq n)) (w (y.1.seq n)).1).atCond q) :
    (DBool.along G (lv δ) t U).atCond q := by
  refine all_num.mpr fun n => (imp_at ..).mpr fun r k b => all_lv.mpr fun i =>
    (imp_at ..).mpr fun s u v => all_num.mpr fun j => (imp_at ..).mpr ?_
  intro z g f'
  obtain rfl := (e n i s (u.trans k)).mp v
  have eq := (UBool.size_at (X := X) (Z := words Z) (d n) j z (g.trans (u.trans k))).mp f'
  subst j
  exact Value.down _ (g.trans (u.trans k)) (a _ ((Local.leN q t n r k).mp b))

theorem writing_at (a : (Z δ).pick q D) {y : Row δ} {w : Writer} (e : Picked X q y)
    (d : ∀ n, (f (y.1.seq n)).pick q (w (y.1.seq n))) (k : Writes (w ∘ y.1.seq) D.real) :
    (writing G (lv δ)).atCond q := by
  have z : (words Z δ).pick q D.real := ⟨D,a,rfl⟩
  obtain ⟨⟨t,b⟩,v⟩ := k
  refine ⟨exO_at (natCast_lt_omega0 t) (along_at e d ?_),all_num.mpr ?_⟩
  · intro n tn
    refine all_num.mpr fun k => (imp_at ..).mpr ?_
    intro r g o
    have low := (Local.ltN r _ _).get o
    apply Value.down _ g
    apply ((UBool.letter_at (X := X) (Z := words Z) (d n) k).iff (UBool.column_at (X := X) (f := f) z k)).of
    rw [UBool.pad,dite_eq_left low]
    exact (b n tn ⟨k,low⟩) ▸ Iff.rfl
  intro k
  obtain ⟨i,g⟩ := v k
  exact exO_at (natCast_lt_omega0 i) (along_at e d fun n r =>
    (Local.ltN q _ _).of (g n r))

end Filter

end
end PaperII.CHSecond
