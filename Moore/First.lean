import Moore.Chart
import Moore.Tuple

/-!
Literal first sentence. The two leading blocks quantify over H(ω₂).
Only equality, membership, Boolean connectives and bounded quantifiers
occur in the compiled matrix.
-/
namespace Moore.Syntax
open Q Branches Cardinal

namespace Lists
abbrev Slot := Fin 2 ⊕ Fin 2
abbrev Test := Q Slot

def r := Q.rel (R := Slot) (.inl 0)
def ht := Q.rel (R := Slot) (.inl 1)
def line := Q.rel (R := Slot) (.inr 0)
def color := Q.rel (R := Slot) (.inr 1)
def two (i j : ℕ) (p : Test) : Test := .all i (.all j p)
def three (i j k : ℕ) (p : Test) : Test := .all i (two j k p)
def four (i j k l : ℕ) (p : Test) : Test := .all i (three j k l p)

-- Variables 0,1,2 are nodes. Variables 3,4,5 are indices.
def domain : Test := two 0 1 ((r 0 1).imp ((r 0 0).and (r 1 1)))
def full : Test := .all 0 ((r 0 0).imp (.ex 3 (ht 0 3)))
def func : Test := three 0 3 4 ((r 0 0).imp ((ht 0 3).imp ((ht 0 4).imp (.eq 3 4))))
def trans : Test := three 0 1 2 ((r 0 1).imp ((r 1 2).imp (r 0 2)))
def mono : Test := four 0 1 3 4 ((r 0 1).imp
  ((ht 0 3).imp ((ht 1 4).imp (.neg (.lt 4 3)))))
def pred : Test := three 1 3 4 ((r 1 1).imp ((ht 1 4).imp
  (.imp (.neg (.lt 4 3)) (.ex 0 ((r 0 1).and (ht 0 3))))))
def uniq : Test := four 0 1 2 3 ((r 0 2).imp ((r 1 2).imp
  ((ht 0 3).imp ((ht 1 3).imp (.eq 0 1)))))

def valid : Test :=
  domain.and (full.and (func.and (trans.and (mono.and (pred.and uniq)))))

def chains : Test := three 3 0 1 ((line 3 0).imp ((line 3 1).imp ((r 0 1).or (r 1 0))))
def covers : Test := three 3 0 4 ((line 3 0).imp (.ex 1 ((line 3 1).and (ht 1 4))))
def assigns : Test := .all 0 ((r 0 0).imp (.ex 5 (.and (.fin 5) (color 0 5))))
def removed (x : ℕ) : Test := .ex 3 (.ex 4 ((ht x 4).and (.and (.lt 3 4) (line 3 x))))
def separates : Test := three 0 1 5 ((r 0 1).imp ((color 0 5).imp
  ((color 1 5).imp (.or (.eq 0 1) ((removed 0).or (removed 1))))))
def output : Test := chains.and (covers.and (assigns.and separates))
def body := valid.imp output

theorem valid_ok (s : Slot → Rel) (v : ℕ → Level) :
    valid.eval s v ↔ Chart.Valid (s (.inl 0)) (s (.inl 1)) := by
  simp [Chart.Valid,valid,domain,full,func,trans,mono,pred,uniq,
    four,three,two,r,ht,Q.eval,Function.update]

theorem output_ok (s : Slot → Rel) (v : ℕ → Level) :
    output.eval s v ↔ Chart.Output (s (.inl 0)) (s (.inl 1)) (s (.inr 0)) (s (.inr 1)) := by
  simp [Chart.Output,Chart.Removed,output,chains,covers,assigns,removed,separates,
    three,two,r,ht,line,color,Q.eval,Function.update]

theorem body_ok (u e : Fin 2 → Rel) :
    body.eval (Sum.elim u e) (fun _ => firstLimit) ↔
      (Chart.Valid (u 0) (u 1) → Chart.Output (u 0) (u 1) (e 0) (e 1)) := by
  rw [body,Q.eval,valid_ok,output_ok]
  rfl
end Lists

def phi : Sentence (Fin 2) (Fin 2) := close Lists.body

def twoR (R S : Rel) (i : Fin 2) : Rel := if i = 0 then R else S

theorem phi_iff : Holds phi ↔ Phi := by
  rw [phi,close_correct,← Chart.assertion_iff]
  constructor
  · intro h R S
    obtain ⟨e,v⟩ := h (twoR R S)
    exact ⟨e 0,e 1,(Lists.body_ok _ _).mp v⟩
  · intro h u
    obtain ⟨L,F,g⟩ := h (u 0) (u 1)
    exact ⟨twoR L F,(Lists.body_ok _ _).mpr g⟩

theorem phi_not_CH (h : Holds phi) : Cardinal.continuum.{0} ≠ ℵ₁ :=
  (phi_iff.mp h).not_CH

theorem sharp (h : Holds phi) (k : FixedPsi) :
    Cardinal.continuum.{0} = ℵ_ 2 := exact_fixed (phi_iff.mp h) k
end Moore.Syntax
