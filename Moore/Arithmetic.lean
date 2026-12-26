import Moore.Bounded
import Moore.ReadingArithmetic

/-!
# Compiled natural arithmetic for the reading test

Slots 17 and 18 hold addition and multiplication graphs. Slot 1 is ω.
Slots 130 through 135 are bound locally. The even bit test reads indices
60 and 61 and candidate 62. The odd bit test reads 61 and candidate 62.
-/
namespace Moore.Arithmetic
open Moore.Bounded Moore.Bounded.Test Moore.Syntax Continuum.FiniteHeight
open Moore.Reading

noncomputable section

def zero (i : ℕ) : Bounded.Test := .all 1 135 (.neg (.lt 135 i))
def next (i j : ℕ) : Bounded.Test :=
  .and (.lt i j) (.all 1 135 (.imp (.lt i 135) (.neg (.lt 135 j))))

def add (i j k : ℕ) : Bounded.Test := .has 17 i [j,k]
def mul (i j k : ℕ) : Bounded.Test := .has 18 i [j,k]

def addZero : Bounded.Test :=
  .all 1 130 (.all 1 131 (.all 1 133
    (.imp (zero 131) (.iff (add 130 131 133) (.eq 130 133)))))

def addNext : Bounded.Test :=
  .all 1 130 (.all 1 131 (.all 1 132 (.all 1 133
    (.imp (next 131 132) (.iff (add 130 132 133)
      (.ex 1 134 (.and (add 130 131 134) (next 134 133))))))))

def mulZero : Bounded.Test :=
  .all 1 130 (.all 1 131 (.all 1 133
    (.imp (zero 131) (.iff (mul 130 131 133) (zero 133)))))

def mulNext : Bounded.Test :=
  .all 1 130 (.all 1 131 (.all 1 132 (.all 1 133
    (.imp (next 131 132) (.iff (mul 130 132 133)
      (.ex 1 134 (.and (mul 130 131 134) (add 134 130 133))))))))

def check : Bounded.Test := .and addZero (.and addNext (.and mulZero mulNext))

def pairing (i j k : ℕ) : Bounded.Test :=
  .or (.and (.lt i j) (.ex 1 131 (.and (mul j j 131) (add 131 i k))))
    (.and (.neg (.lt i j)) (.ex 1 131 (.ex 1 132
      (.and (mul i i 131) (.and (add 131 i 132) (add 132 j k))))))

def Even : Bounded.Test := .ex 1 130 (.and (pairing 60 61 130) (add 130 130 62))
def Odd : Bounded.Test := .ex 1 130 (.and (add 61 61 130) (next 130 62))

def Valid (v : ℕ → H) : Prop :=
  Check.Arithmetic.Laws (Check.Arithmetic.graph (v 17)) (Check.Arithmetic.graph (v 18))

theorem has_iff (R : H) (i j k : ℕ) :
    Has R (num i) [num j,num k] ↔ Check.Arithmetic.graph R i j k := by
  unfold Check.Arithmetic.graph
  rw [mem_repr]
  rfl

variable {v : ℕ → H} {m n k : ℕ}

theorem check_eval (h : v 1 = zeroHeight 1) : check.eval v ↔ Valid v := by
  simp [check,addZero,addNext,mulZero,mulNext,zero,next,add,mul,Bounded.Test.eval,h,an,en,
    num_eq,num_lt,has_iff,Valid,Check.Arithmetic.Laws,Check.Arithmetic.Zero,Check.Arithmetic.Next]

theorem even_eval (h : v 1 = zeroHeight 1) (ok : Valid v)
    (hm : v 60 = num m) (hn : v 61 = num n) (hk : v 62 = num k) :
    Even.eval v ↔ k = 2 * Nat.pair m n := by
  refine Iff.trans ?_ ((Check.Arithmetic.even_iff ok m n k).trans eq_comm)
  simp [Even,pairing,add,mul,Bounded.Test.eval,h,hm,hn,hk,en,num_lt,has_iff,
    Check.Arithmetic.Even,Check.Arithmetic.Pairing]

theorem odd_eval (h : v 1 = zeroHeight 1) (ok : Valid v)
    (hn : v 61 = num n) (hk : v 62 = num k) :
    Odd.eval v ↔ k = 2 * n + 1 := by
  refine Iff.trans ?_ ((Check.Arithmetic.odd_iff ok n k).trans eq_comm)
  simp [Odd,add,next,Bounded.Test.eval,h,hn,hk,an,en,num_lt,has_iff,
    Check.Arithmetic.Odd,Check.Arithmetic.Next]

theorem Valid.replace {w : ℕ → H} (ok : Valid v) (ha : w 17 = v 17) (hm : w 18 = v 18) :
    Valid w := by
  unfold Valid
  rw [ha,hm]
  exact ok

theorem exists_valid (v : ℕ → H) :
    ∃ p m : H, Valid (Function.update (Function.update v 17 p) 18 m) := by
  obtain ⟨p,m,h⟩ := Check.Arithmetic.laws_exist
  exact ⟨p,m,by simpa [Valid] using h⟩

theorem exists_check (v : ℕ → H) (h : v 1 = zeroHeight 1) :
    ∃ w : ℕ → H, (∀ i, i ≠ 17 → i ≠ 18 → w i = v i) ∧ check.eval w := by
  obtain ⟨p,m,ok⟩ := exists_valid v
  exact ⟨_,fun i ha hm => by simp [ha,hm],(check_eval (by simp [h])).mpr ok⟩

end
end Moore.Arithmetic
