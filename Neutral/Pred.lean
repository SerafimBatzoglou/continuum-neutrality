import Neutral.Logic

/-! A literal bounded matrix for prediction. Tables for bit streams use
the diagonal of the first and last coordinates of the ternary relation. -/
namespace Neutral.Pred
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Moore.Bounded.Test Continuum.FiniteHeight Ordinal
open scoped Classical
noncomputable section

def data (x : H) : Stream := fun i n => decide (tableOf x i n i)
theorem data_true (x : H) (i : I) (n : ℕ) : tableOf x i n i ↔ data x i n = true := by
  simp [data]

theorem data_onto (X : Stream) : ∃ x : H, data x = X := by
  obtain ⟨x,hx⟩ := table_onto (fun i n _ => X i n = true)
  exact ⟨x,funext fun i => funext fun n => by simp [data,hx]⟩

def word (len : I → ℕ) (bits : Stream) : Writer :=
  fun i => ⟨len i,fun k => bits i k.val⟩

theorem word_onto (f : Writer) : ∃ len bits, word len bits = f := by
  refine ⟨fun i => (f i).1,fun i n => if h : n < (f i).1 then (f i).2 ⟨n,h⟩ else false,?_⟩
  funext i
  simp [word]

def Length (t : H) (len : I → ℕ) : Prop := ∀ i n, tableOf t i n i ↔ n = len i

theorem length_onto (len : I → ℕ) : ∃ t : H, Length t len := by
  obtain ⟨t,ht⟩ := table_onto (fun i n _ => n = len i)
  exact ⟨t,by simp [Length,ht]⟩

def Entry (t : H) (d : I) (n : ℕ) (i : I) : Prop :=
  ∀ j : I, tableOf t d n j ↔ i < j

theorem entry_iff {C : LadderTable} {t : H} (e : tableOf t = table C)
    {d : I} {n : ℕ} {i : I} (hi : i.toOrd.val = C d.toOrd.val n) (j : I) :
    Entry t d n j ↔ j = i := by
  have eq (k : I) : tableOf t d n k ↔ i < k := by
    rw [e,table,←hi]
    exact Ordinal.ToType.mk.symm.lt_iff_lt
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun a =>
      lt_irrefl _ ((h j).mp ((eq j).mpr a))) (le_of_not_gt fun a =>
        lt_irrefl _ ((eq i).mp ((h i).mpr a)))
  · rintro rfl; exact eq

def ladder_seq (C : LadderTable) (d : I) (n : ℕ) : I := index (C d.toOrd.val n)

theorem ladderSeq_ok {C : LadderTable} (g : GoodLadder C) {d : I} (l : AtLimit d) (n : ℕ) :
    (ladder_seq C d n).toOrd.val = C d.toOrd.val n :=
  index_val (((g _ d.toOrd.property l).2.1 n).trans d.toOrd.property)

def Raw (v : Env) : Prop :=
  ∀ d : I, Limit d →
    ((∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i : I, Entry (v 5) d n i →
      ∀ l : ℕ, tableOf (v 20) i l i → ∀ k : ℕ, k < l →
        (tableOf (v 21) i k i ↔ tableOf (v 22) d k d)) ∧
    (∀ k : ℕ, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i : I, Entry (v 5) d n i →
      ∀ l : ℕ, tableOf (v 20) i l i → k < l)) ∧
    ∃ j : ℕ, ∀ k p : ℕ, Check.Arithmetic.Pairing
      (Check.Arithmetic.graph (v 17)) (Check.Arithmetic.graph (v 18)) j k p →
      (tableOf (v 6) d k d ↔ tableOf (v 22) d p d)

theorem raw_iff {v : Env} {C : LadderTable} {len : I → ℕ}
    (g : GoodLadder C) (e : tableOf (v 5) = table C) (l : Length (v 20) len)
    (a : Moore.Arithmetic.Valid v) :
    Raw v ↔ Prediction C (data (v 6)) (word len (data (v 21))) (data (v 22)) := by
  apply forall_congr'
  intro d
  rw [limit_iff]
  apply forall_congr'
  intro hd
  let L := ladder_seq C d
  have eq (n) : (L n).toOrd.val = C d.toOrd.val n := ladderSeq_ok g hd n
  have ew : (∃ y : ℕ → I, (∀ n, (y n).toOrd.val = C d.toOrd.val n) ∧
      Writes (word len (data (v 21)) ∘ y) (data (v 22) d)) ↔
      Writes (word len (data (v 21)) ∘ L) (data (v 22) d) := by
    refine ⟨?_,fun w => ⟨L,eq,w⟩⟩
    rintro ⟨y,hy,w⟩
    have h : y = L := funext fun n => Ordinal.ToType.mk.symm.injective
      (Subtype.ext ((hy n).trans (eq n).symm))
    exact h ▸ w
  rw [ew]
  apply and_congr
  · unfold Length at l
    simp only [entry_iff e (eq _),l,forall_eq]
    simp only [data_true,← Bool.eq_iff_iff,
      Writes,Agrees,Function.comp_apply,word,Fin.forall_iff]
  · simp only [Check.Arithmetic.pairing_iff a,forall_eq',data_true,← Bool.eq_iff_iff,
      funext_iff,column]
/-- Slots 5 and 6 are C,X. Slots 20,21,22 encode length, bits and columns.
17,18 carry arithmetic. Bound variables are fresh for every clause. -/
def cell (r i n : ℕ) : Bounded.Test := .has r i [n,i]
def value : Bounded.Test := allI 58 (.iff (look 50 51 58) (.lt 52 58))
def total : Bounded.Test := allI 52 (exN 53 (allN 54 (.iff (cell 20 52 54) (.eq 54 53))))

def along (p : Bounded.Test) : Bounded.Test :=
  allN 51 (.imp (leq 57 51) (allI 52 (.imp value (allN 53 (.imp (cell 20 52 53) p)))))

def tailBit : Bounded.Test :=
  exN 57 (along (allN 54 (.imp (.lt 54 53) (.iff (cell 21 52 54) (cell 22 50 54)))))
def diverge : Bounded.Test := allN 54 (exN 57 (along (.lt 54 53)))
def columns : Bounded.Test := exN 55 (allN 54 (allN 56
  (.imp (Moore.Arithmetic.pairing 55 54 56) (.iff (cell 6 50 54) (cell 22 50 56)))))
def rawTest : Bounded.Test :=
  allI 50 (.imp (lim 50) (.and (.and tailBit diverge) columns))

theorem total_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    total.eval v ↔ ∃ len, Length (v 20) len := by
  simp [total,cell,allI,exN,allN,Bounded.Test.eval,hm,al,Function.update,ho,an,en,num_eq,look_ok]
  constructor
  · intro h; choose l hl using h; exact ⟨l,hl⟩
  · rintro ⟨l,hl⟩; exact fun i => ⟨l i,hl i⟩

set_option maxHeartbeats 1500000 in
theorem raw_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    rawTest.eval v ↔ Raw v := by
  simp [rawTest,lim,tailBit,diverge,columns,along,value,look,cell,leq,allN,exN,allI,exI,
    Moore.Arithmetic.pairing,Moore.Arithmetic.add,Moore.Arithmetic.mul,
    Bounded.Test.eval,Function.update,hm,ho,al,an,el,en,look_ok,num_lt,val_lt,
    Moore.Arithmetic.has_iff,Raw,Entry,Limit,Check.Arithmetic.Pairing]

end
end Neutral.Pred
