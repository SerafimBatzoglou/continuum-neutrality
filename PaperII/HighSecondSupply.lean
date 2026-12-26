import PaperII.HighSecondBranch

/-! # Joint Boolean witnesses for all bits of any scheduled word

A single profile path is used for every bit. Both height comparisons
are the actual lengths of the numbered histories. The branch and
color graphs are assembled before the bit is decided.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Moore.PsiBool (lv lev lv_lt lv_lev)
open Moore.Reading
open Ordinal

namespace Program
open Continuum (Value)
open Continuum.Value (some_at imp_at)
open Moore.PsiBool (lv_inj lv_ord lev_lv exO_at Binary)
variable {P : Program θ κ Registry} {T : Presentation P.F θ.ord} {p q : Cond _ T}

namespace Page
open Continuum.BooleanTest (pull)
open Moore.PsiBool (decided number number_nat)
variable {i : O} (A : Page P i) (hi : i < θ.ord) (strict : 1 < i)
  (π : Restriction T A.R) (l : Index κ) {n : ℕ} {d : Bool}

def reply (T : Presentation P.F θ.ord) (hi : i < θ.ord) (l : Index κ) : PsiBool.Data (Cond _ T)
  | 21 => fun xs => match xs with
    | [x,y] => heights T x y
    | _ => ⊥
  | 22 => fun xs => match xs with
    | [x] => path T (slot hi l) x
    | _ => ⊥
  | 23 | 24 => fun xs => match xs with
    | [_,x,y] => heights T x y
    | _ => ⊥
  | 25 => fun xs => match xs with
    | [n,x] => line T hi l (number n) x
    | _ => ⊥
  | 26 => fun xs => match xs with
    | [n,x,y] => tint T hi l (number n) x y
    | _ => ⊥
  | _ => ⊥

abbrev graph := env T (PsiBool.unary (PsiBool.letters (real A π l))) (reply T hi l)

theorem main (p : Cond _ T) : (PsiBool.main (graph A hi π l)).atCond p :=
  mainBranch p (PsiBool.unary (PsiBool.letters (real A π l))) (reply T hi l) (slot hi l)

include strict

theorem side (n : ℕ) (d : Bool) (p : Cond _ T) (h : (decided (real A π l n) d).atCond p) :
    (PsiBool.positive (graph A hi π l) n d.toNat).atCond p ∧
    (PsiBool.negative (graph A hi π l) n (!d).toNat).atCond p := by
  let g := graph A hi π l
  have pathEq : ∀ j, g 22 [lv j] = path T (slot hi l) (lv j) := fun _ => rfl
  have b : (fun x => g 25 [n,x]) = line T hi l n := by
    change line T hi l (number n) = _
    rw [number_nat]
  have c : (fun x k => g 26 [n,x,k]) = tint T hi l n := by
    change tint T hi l (number n) = _
    rw [number_nat]
  change (PsiBool.positive g _ _).atCond p ∧ (PsiBool.negative g _ _).atCond p
  rw [PsiBool.positive,PsiBool.negative,b,c]
  exact ⟨A.branch hi strict π l (sideGraph pathEq n d) h,
    A.specialize hi strict π l (sideGraph pathEq n (!d)) h⟩

theorem sides (p : Cond _ T) : (PsiBool.sides (graph A hi π l)).atCond p := by
  apply PsiBool.all_num.mpr
  intro n
  have e : graph A hi π l 6 [n] = real A π l n := congrArg (real A π l) (number_nat n)
  rw [e]
  refine ⟨(imp_at ..).mpr ?_,(imp_at ..).mpr ?_⟩
  · intro q _ h
    simpa only [Value.inf_at,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
      using A.side hi strict π l n true q h
  intro q _ h
  simpa only [Value.inf_at,Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
    using A.side hi strict π l n false q h

include hi in
theorem writes : PsiBool.Writes (key T) (real A π l) :=
  fun p => ⟨p,le_rfl,reply T hi l,A.main hi π l p,A.sides hi strict π l p⟩

end Page

theorem supply (e : P.reader = Registry.reader) (T : Presentation P.F θ.ord) :
    PsiBool.ScheduledSupply (Cond _ T) θ :=
  (release T e).supply fun _ hi strict A π l => A.writes hi strict π l

end Program
end
end PaperII.HighSecond
