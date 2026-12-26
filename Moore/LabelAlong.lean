import Moore.Along
import Moore.TableEval

/-!
# Evaluating a ladder at countably many rows

Keep the original Boolean name on the requested rows. Fill all
other rows by a fixed ground ladder, so their digit and cofinality
requests hold at every condition. This gives a total good ladder
on a directed family meeting only countably many dense sets.
-/

namespace Moore.Iteration.Label
open Moore.Traces Game.Forced Ordinal Cardinal Reading Set
open Continuum (Value)
open scoped Classical
noncomputable section

variable {P : Type} [Preorder P] {t : Table P} {C : LadderTable}
    {s : Set O} {δ : Mu} {p : P}

def trimmed (s : Set O) (C : LadderTable) (t : Table P) : Table P :=
  fun a => if a.1.toOrd.val ∈ s then t a else
    Value.const P (C a.1.toOrd.val a.2.1 = a.2.2.toOrd.val)

theorem on_row (m : δ.toOrd.val ∈ s) (n : ℕ) (j : Mu) :
    trimmed s C t (δ,n,j) = t (δ,n,j) := by simp [trimmed,m]

theorem off_row (m : δ.toOrd.val ∉ s) (n : ℕ) (j : Mu) :
    (trimmed s C t (δ,n,j)).atCond p ↔ C δ.toOrd.val n = j.toOrd.val := by
  simp [trimmed,m,Value.const]

theorem mu_lt (δ : Mu) : δ.toOrd.val < ω₁ := δ.toOrd.property.trans_eq (ord_aleph 1)

theorem default_digit (m : δ.toOrd.val ∉ s) (g : GoodLadder C)
    (l : Order.IsSuccLimit δ.toOrd.val) (n : ℕ) (p : P) :
    p ∈ digit (trimmed s C t) δ n := by
  obtain ⟨j,e⟩ := muPoint (((g _ (mu_lt δ) l).2.1 n).trans (mu_lt δ))
  exact ⟨j,(off_row m n j).mpr e.symm⟩

theorem default_high (m : δ.toOrd.val ∉ s) (g : GoodLadder C)
    (l : Order.IsSuccLimit δ.toOrd.val) {b : Mu} (low : b < δ) (p : P) :
    p ∈ high (trimmed s C t) δ b := by
  have ok := g _ (mu_lt δ) l
  obtain ⟨n,hn⟩ := ok.2.2 b.toOrd.val (ToType.mk.symm.strictMono low)
  obtain ⟨j,e⟩ := muPoint ((ok.2.1 n).trans (mu_lt δ))
  exact ⟨n,j,ToType.mk.symm.le_iff_le.mp (hn.trans_eq e.symm),(off_row m n j).mpr e.symm⟩

theorem trimmed_ladder (s : Set O) (g : GoodLadder C) (h : Ladder t) :
    Ladder (trimmed s C t) := by
  intro δ l p
  by_cases m : δ.toOrd.val ∈ s
  · simpa only [on_row m] using h δ l p
  have ok := g _ (mu_lt δ) l
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    exact (Value.some_at ..).mpr fun q _ => ⟨q,le_rfl,default_digit m g l n q⟩
  · intro n i j a b
    exact ToType.mk.symm.injective (Subtype.ext (((off_row m n i).mp a).symm.trans
      ((off_row m n j).mp b)))
  · intro n i a
    exact ToType.mk.symm.lt_iff_lt.mp (((off_row m n i).mp a).symm.trans_lt (ok.2.1 n))
  · intro n k lt i j a b
    exact ToType.mk.symm.lt_iff_lt.mp (((off_row m n i).mp a).symm.trans_lt
      ((ok.1 lt).trans_eq ((off_row m k j).mp b)))
  intro b low
  obtain ⟨n,j,le,e⟩ := default_high (t := t) m g l low p
  apply (Value.some_at ..).mpr
  intro q qp
  refine ⟨q,le_rfl,n,(Value.some_at ..).mpr ?_⟩
  exact fun r rq => ⟨r,le_rfl,⟨j,le⟩,(trimmed _ _ _ _).down (rq.trans qp) e⟩

theorem row_count (i : Mu) : (Iio i).Countable := by
  let f := fun j : Mu => j.toOrd.val
  have inj : Function.Injective f := Subtype.val_injective.comp ToType.mk.symm.injective
  exact ((countable_Iio_of_lt_omega_one (mu_lt i)).preimage inj).mono
    fun j h => ToType.mk.symm.strictMono h

theorem along_hits (p : P) (cnt : s.Countable) (g : GoodLadder C) (h : Ladder t) :
    Along p fun G => Hits G (trimmed s C t) := by
  let U := {i : Mu | i.toOrd.val ∈ s ∧ Order.IsSuccLimit i.toOrd.val}
  have cntU : U.Countable :=
    (cnt.preimage (show Function.Injective (fun i : Mu => i.toOrd.val) from
      Subtype.val_injective.comp ToType.mk.symm.injective)).mono (fun _ m => m.1)
  let z := trimmed s C t
  have ok := trimmed_ladder s g h
  have pay : Along p fun G => ∀ i ∈ U,
      (∀ n, ∃ q ∈ G, q ∈ digit z i n) ∧
      (∀ b ∈ Iio i, ∃ q ∈ G, q ∈ high z i b) := by
    apply Along.each cntU
    intro i mi
    exact (Along.count (fun n => Along.one (digit z i n)
      (fun q _ => digit_dense ok mi.2 n q))).and
        (Along.each (row_count i) (fun b hb => Along.one (high z i b)
          (fun q _ => high_dense ok mi.2 hb q)))
  apply pay.mono
  intro G a hit
  constructor
  · intro i l n
    by_cases m : i.toOrd.val ∈ s
    · exact (hit i ⟨m,l⟩).1 n
    exact ⟨p,a.mem,default_digit m g l n p⟩
  intro i l b low
  by_cases m : i.toOrd.val ∈ s
  · exact (hit i ⟨m,l⟩).2 b low
  exact ⟨p,a.mem,default_high m g l low p⟩

theorem along_ladder (p : P) (cnt : s.Countable) (g : GoodLadder C) (h : Ladder t) :
    Along p fun G => ∃ E, GoodLadder E ∧ Log.TableMatches G E (decisions (trimmed s C t)) :=
  (along_hits p cnt g h).mono fun _ a hit => hit.table (trimmed_ladder _ g h) a.dir

end
end Moore.Iteration.Label
