import PaperII.ACodePresent
/-! # Bounded arithmetic for ALM's membership bits

The odd positions mark the graph of the key restriction. Address
2^(i+1) (2j+1) gives the membership relation between the i-th and
j-th sets of the presentation. A single ternary relation in slot 21
is verified by doubling, with addition and multiplication in 17, 18.
-/
namespace Neutral.ACode.Bits
open Moore Moore.Syntax Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Continuum.FiniteHeight Reading.Check.Arithmetic
noncomputable section

def law (plus index : Triple) : Prop :=
  (∀ i j k, Reading.Check.Arithmetic.Zero i → (index i j k ↔ ∃ d, Odd plus j d ∧ plus d d k)) ∧
  ∀ i a j k, Next i a → (index a j k ↔ ∃ d, index i j d ∧ plus d d k)

def addr (i j : ℕ) := 2^(i+1) * (2*j+1)

theorem addr_succ (i j : ℕ) : addr (i+1) j = addr i j + addr i j := by
  rw [addr,addr,pow_succ _ (i+1),Nat.mul_comm _ 2,Nat.mul_assoc,two_mul]

theorem law_iff {plus times index : Triple} (h : Laws plus times) :
    law plus index ↔ ∀ i j k, index i j k ↔ addr i j = k := by
  have hp := (laws_iff.mp h).1
  have a (j) : addr 0 j = 2*j+1 + (2*j+1) := by
    rw [addr,pow_one,two_mul]
  constructor
  · rintro ⟨hz,hs⟩ i j k
    induction i generalizing k with
    | zero =>
      rw [hz 0 j k (zero_iff.mpr rfl)]
      simp only [odd_iff h,hp,a,exists_eq_left']
    | succ i ih =>
      rw [hs i _ j k (next_iff.mpr rfl)]
      simp only [ih,hp,addr_succ,exists_eq_left']
  intro eq
  constructor
  · intro i j k hi
    rw [zero_iff.mp hi]
    simp only [eq,hp,odd_iff h,a,exists_eq_left']
  intro i l j k hi
  rw [← next_iff.mp hi]
  simp only [eq,hp,addr_succ,exists_eq_left']

def test : Test :=
  .and (allN 60 (allN 61 (allN 64 (.imp (Moore.Arithmetic.zero 60)
    (.iff (.has 21 60 [61,64]) (exN 62
      (.and Moore.Arithmetic.Odd (.has 17 62 [62,64]))))))))
    (allN 60 (allN 63 (allN 61 (allN 64 (.imp (Moore.Arithmetic.next 60 63)
      (.iff (.has 21 63 [61,64]) (exN 62
        (.and (.has 21 60 [61,62]) (.has 17 62 [62,64])))))))))

def Valid (v : Env) : Prop :=
  Moore.Arithmetic.Valid v ∧ law (graph (v 17)) (graph (v 21))

def checked : Test := .and Moore.Arithmetic.check test

variable {v : Env}

theorem check_ok (ho : v 1 = zeroHeight 1) : checked.eval v ↔ Valid v := by
  rw [checked,Test.eval,Moore.Arithmetic.check_eval ho]
  simp [test,allN,exN,Moore.Arithmetic.zero,Moore.Arithmetic.next,Moore.Arithmetic.Odd,
    Moore.Arithmetic.add,Test.eval,ho,an,en,num_lt,Moore.Arithmetic.has_iff,
    Valid,law,Reading.Check.Arithmetic.Zero,Next,Reading.Check.Arithmetic.Odd]

theorem exists_valid : ∃ plus times idx, Laws (graph plus) (graph times) ∧
    law (graph plus) (graph idx) := by
  obtain ⟨p,m,h⟩ := laws_exist
  obtain ⟨r,hr⟩ := graph_onto (fun i j k => addr i j = k)
  exact ⟨p,m,r,h,(law_iff h).mpr (by rw [hr]; exact fun _ _ _ => Iff.rfl)⟩

open Moore.Reading Ordinal
open scoped Classical

def stream (x : H) : Stream := fun δ i => decide (Has x (val δ) [num i])

theorem stream_true (x : H) (δ : I) (i : ℕ) :
    stream x δ i = true ↔ Has x (val δ) [num i] := by
  rw [stream,decide_eq_true_eq]

theorem data_eq {c : O} (hc : c < ω_ 2) (v : Env) :
    data ((witness v).graphs hc) = stream (v 14) := by
  funext δ i
  rw [Bool.eq_iff_iff,data,decide_eq_true_eq,stream_true]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

/-- Slots 19, 20 contain the pool and the graph of the enumerations.
The bit graph in 14 uses slot 50 for the countable ordinal. -/
def total : Test :=
  allN 60 (.ex 19 63 (.and (.has 20 50 [60,63])
    (.all 19 64 (.imp (.has 20 50 [60,64]) (.eq 64 63)))))

def linked : Test := exN 62 (.and (.has 21 60 [61,62]) (.has 14 50 [62]))

def transitive : Test :=
  allN 61 (.all 19 63 (.imp (.has 20 50 [61,63])
    (.and (.all 63 64 (.ex 1 60 (.and linked (.and (.lt 64 19) (.has 20 50 [60,64])))))
      (allN 60 (.imp linked (.all 19 64 (.imp (.has 20 50 [60,64]) (.lt 64 63))))))))

def selected : Test := exN 62 (.and Moore.Arithmetic.Odd (.has 14 50 [62]))

def digit : Test :=
  .or (.and (.has 7 68 []) (exN 66 (.and (Moore.Arithmetic.zero 66)
    (Moore.Arithmetic.next 66 65))))
    (.and (.neg (.has 7 68 [])) (Moore.Arithmetic.zero 65))

def mark : Test := exN 65 (.and digit
    (.and (.has 19 68 [65]) (.has 20 50 [61,68,65])))

def marks : Test :=
  .and (allI 68 (.imp (.lt 68 50) (exN 61 (.and selected mark))))
    (allN 61 (exN 62 (.and Moore.Arithmetic.Odd
      (.imp (.has 14 50 [62]) (exI 68 (.and (.lt 68 50) mark))))))

def presentations : Test := allI 50 (.and total (.and transitive marks))

theorem digit_iff (z : H) (i : I) (d : ℕ) :
    ((Has z (val i) [] ∧ ∃ n, (∀ m : ℕ, n ≤ m) ∧
      n < d ∧ ∀ m : ℕ, n < m → d ≤ m) ∨
      (¬ Has z (val i) [] ∧ ∀ m, d ≤ m)) ↔
      (if i ∈ keyOf z then 1 else 0) = d := by
  have eq : i ∈ keyOf z ↔ Has z (val i) [] := by
    simp only [keyOf,Set.mem_ofPred_eq,mem_repr]
    rfl
  rw [eq]
  have l (n : ℕ) : (∀ m : ℕ, n ≤ m) ↔ n = 0 := Osc.least n
  have h (i j : ℕ) : (i < j ∧ ∀ m : ℕ, i < m → j ≤ m) ↔ i+1 = j := by
    simpa [Next] using (next_iff (i := i) (j := j))
  by_cases hu : Has z (val i) [] <;> simp [hu,l,h,eq_comm]

theorem presentations_ok (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) (ok : Valid v) :
    presentations.eval v ↔ Filled (keyOf (v 7)) (stream (v 14)) (v 19) (v 20) := by
  have odd (j k : ℕ) :
      (∃ d, graph (v 17) j j d ∧ d < k ∧ ∀ m : ℕ, d < m → k ≤ m) ↔ 2*j+1 = k := by
    simpa [Reading.Check.Arithmetic.Odd,Next] using (odd_iff ok.1 j k)
  have idx := (law_iff ok.1).mp ok.2
  simp [presentations,total,transitive,linked,marks,mark,selected,digit,allI,allN,exI,exN,
    Moore.Arithmetic.Odd,Moore.Arithmetic.zero,Moore.Arithmetic.next,Moore.Arithmetic.add,
    Test.eval,hm,ho,al,el,an,en,val_lt,num_lt,Moore.Arithmetic.has_iff,odd,idx,digit_iff]
  simp only [All,Ex,Filled,Full,Entry,ALM.link,stream_true,addr,marked,and_imp,and_assoc]
  rfl

end
end Neutral.ACode.Bits
