import Moore.Bounded
import Moore.ReadingInput

/-!
Membership checks for arbitrary ladder inputs. Slot 0 is ω₁, slot 1
is ω and slot 5 is the ternary comparison table.
-/
namespace Moore.Bounded
open Moore.Syntax Moore.Reading.Check
open Continuum.FiniteHeight
open Test

abbrev Env := ℕ → H

def leq (i j : ℕ) : Test := .neg (.lt j i)
def allI := Test.all 0
def exI := Test.ex 0
def allN := Test.all 1
def exN := Test.ex 1
def allX := Test.all 2
def exX := Test.ex 2

def witness (v : Env) : Witness :=
  ⟨v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16⟩

def look (d n r : ℕ) : Test := .has 5 d [n,r]

theorem look_ok (z : H) (i : Reading.I) (j : ℕ) (k : Reading.I) :
    Has z (val i) [num j,val k] ↔ tableOf z i j k := by
  unfold tableOf
  rw [mem_repr]
  rfl

def lim (d : ℕ) : Test :=
  .and (exI 106 (.lt 106 d))
    (allI 106 (.imp (.lt 106 d) (exI 107 (.and (.lt 106 107) (.lt 107 d)))))

def ladder (d : ℕ) : Test :=
  .and (allN 106 (look d 106 d))
    (.and (allN 106 (allN 107 (.imp (.lt 106 107)
      (exI 108 (.and (look d 106 108) (.neg (look d 107 108)))))))
      (allI 108 (.imp (.lt 108 d) (exN 106 (.neg (look d 106 108))))))

def guard : Test :=
  .and (allI 50 (allN 51 (.or (allI 52 (.neg (look 50 51 52)))
    (exI 53 (allI 52 (.iff (look 50 51 52) (.lt 53 52)))))))
    (allI 50 (.imp (lim 50) (ladder 50)))

theorem guard_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    guard.eval v ↔ IsTable (tableOf (v 5)) := by
  simp [guard,lim,ladder,look,allI,allN,exI,exN,Test.eval,Function.update,
    hm,ho,al,an,el,en,look_ok,num_lt,val_lt,Reading.Limit,IsTable,Ladder]

def zero (n : ℕ) : Test := allN 119 (.neg (.lt 119 n))
def succ (i j : ℕ) : Test :=
  .and (.lt i j) (allN 119 (.imp (.lt i 119) (leq j 119)))

theorem zero_iff (k : ℕ) : (∀ n, ¬ n < k) ↔ k = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos (h 0),fun h n => by simp [h]⟩

theorem succ_iff (i j : ℕ) : (i < j ∧ ∀ n, i < n → ¬ n < j) ↔ j = i+1 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (h.2 _ (Nat.lt_succ_self _))) h.1
  · rintro rfl
    exact ⟨Nat.lt_succ_self _,fun _ h => not_lt_of_ge h⟩
end Moore.Bounded
