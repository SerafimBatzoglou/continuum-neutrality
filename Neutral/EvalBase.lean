import Neutral.DirectSyntax

/-! Bounded arithmetic and graph checks for evaluating codes. -/
namespace Neutral.EvalSyntax
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Moore.Bounded.Test Continuum.FiniteHeight Ordinal
open scoped Classical
noncomputable section

def Names (z : H) (v : ℕ → I) := ∀ n i, tableOf z firstLimit n i ↔ v n = i
theorem names_onto (v : ℕ → I) : ∃ z, Names z v := by
  obtain ⟨z,hz⟩ := table_onto (fun _ n i => v n = i)
  exact ⟨z,by simp [Names,hz]⟩

def label (r n i : ℕ) : Bounded.Test := .has r 1 [n,i]
def functionTest (r : ℕ) : Bounded.Test :=
  allN 40 (exI 45 (allI 46 (.iff (label r 40 46) (.eq 45 46))))

theorem lab_ok (z : H) (n : ℕ) (i : I) :
    Has z (zeroHeight 1) [num n,val i] ↔ tableOf z firstLimit n i := by
  rw [← omega_val,look_ok]

theorem function_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (r : ℕ) (a : r < 40) : (functionTest r).eval v ↔ ∃ w, Names (v r) w := by
  have ne : r ≠ 40 := a.ne
  have ne' : r ≠ 45 := by omega
  have ne'' : r ≠ 46 := by omega
  simp [functionTest,allN,allI,exI,label,Bounded.Test.eval,Function.update,hm,ho,al,el,
    an,lab_ok,val_inj.eq_iff,ne,ne',ne'']
  constructor
  · intro h; choose w hw using h; exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩; exact fun n => ⟨w n,hw n⟩

def Pairs (z : H) := ∀ i j k, Check.Arithmetic.graph z i j k ↔ Nat.pair i j = k
theorem pairs_exist : ∃ z, Pairs z := by
  obtain ⟨z,hz⟩ := Check.Arithmetic.graph_onto (fun i j k => Nat.pair i j = k)
  exact ⟨z,by simp [Pairs,hz]⟩

def pair (i j k : ℕ) : Bounded.Test := .has 28 i [j,k]
def pairTest := allN 40 (allN 41 (allN 42
  (.iff (pair 40 41 42) (Moore.Arithmetic.pairing 40 41 42))))

theorem pair_ok (v : Env) (ho : v 1 = zeroHeight 1) (a : Moore.Arithmetic.Valid v) :
    pairTest.eval v ↔ Pairs (v 28) := by
  unfold Pairs
  simp only [← Check.Arithmetic.pairing_iff a]
  simp [pairTest,pair,allN,Moore.Arithmetic.pairing,Moore.Arithmetic.mul,Moore.Arithmetic.add,
    Bounded.Test.eval,Function.update,ho,an,en,num_lt,Moore.Arithmetic.has_iff,Check.Arithmetic.Pairing]

def Tags (v : Env) : Prop :=
  v 30 = num 0 ∧ v 31 = num 1 ∧ v 32 = num 2 ∧ v 33 = num 3 ∧ v 34 = num 4
def tagTest : Bounded.Test :=
  .and (.lt 30 1) (.and (.lt 31 1) (.and (.lt 32 1) (.and (.lt 33 1) (.and (.lt 34 1)
    (.and (zero 30) (.and (Bounded.succ 30 31) (.and (Bounded.succ 31 32)
      (.and (Bounded.succ 32 33) (Bounded.succ 33 34)))))))))

theorem tag_ok (v : Env) (ho : v 1 = zeroHeight 1) : tagTest.eval v ↔ Tags v := by
  have step (i j) : (i < j ∧ ∀ m : ℕ, i < m → j ≤ m) ↔ j = i+1 := by
    simpa using succ_iff i j
  have aux (i j k l m : ℕ) (hi : v 30 = num i) (hj : v 31 = num j)
      (hk : v 32 = num k) (hl : v 33 = num l) (hm : v 34 = num m) :
      tagTest.eval v ↔ Tags v := by
    simp [tagTest,Bounded.zero,Bounded.succ,leq,allN,Bounded.Test.eval,Function.update,ho,hi,hj,hk,hl,hm,
      nrange,num_eq,num_lt,an,Osc.least,step,Tags]
    omega
  constructor
  · intro h
    have b := h
    simp only [tagTest,Bounded.Test.eval,ho] at b
    obtain ⟨i,hi⟩ := (nrange _).mp b.1
    obtain ⟨j,hj⟩ := (nrange _).mp b.2.1
    obtain ⟨k,hk⟩ := (nrange _).mp b.2.2.1
    obtain ⟨l,hl⟩ := (nrange _).mp b.2.2.2.1
    obtain ⟨m,hm⟩ := (nrange _).mp b.2.2.2.2.1
    exact (aux i j k l m hi.symm hj.symm hk.symm hl.symm hm.symm).mp h
  · intro h
    exact (aux _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).mpr h

theorem slot_bit (z : H) (n : ℕ) :
    Has z (zeroHeight 1) [num n,zeroHeight 1] ↔ DirectSyntax.real z n = true := by
  rw [← omega_val,look_ok,Pred.data_true]
  rfl

def readBit (z n : ℕ) := Pred.cell z 1 n
def bit (tag i j : ℕ) : Bounded.Test :=
  exN 60 (exN 61 (.and (pair i j 60) (.and (pair tag 60 61) (readBit 23 61))))
def xt : Bounded.Test := exN 62 (.and (pair 41 42 62) (bit 33 40 62))
def ct : Bounded.Test := exN 63 (exN 62 (.and (pair 42 43 63)
  (.and (pair 41 63 62) (bit 34 40 62))))

end
end Neutral.EvalSyntax
