import PaperII.CHFirstRaw
/-! # The three ground arithmetic relations -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Cardinal
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


variable [Nonempty P]
open Moore.Bounded Moore.Arithmetic ACode.Bits Check.Arithmetic

def arithName (P : Type) [Preorder P] [Nonempty P] (F : Triple) : Obj P :=
  write ω 2 (fun l => match l with
    | [i,j,k] => Value.const P (F (number i) (number j) (number k))
    | _ => ⊥)

def triple (x : Obj P) (i j k : O) : Value P :=
  bSet.pair (ground _ i) (bSet.pair (ground _ j) (ground _ k)) ∈ᴮ x

theorem arith_at (p : P) (F : Triple) (i j k : ℕ) :
    Local p (triple (arithName P F) i j k) (F i j k) := by
  change Local p (trace (arithName P F) [i,j,k]) _
  rw [arithName,trace_write _ (by rfl) (by simp [natCast_lt_omega0])]
  simp only [number_nat]
  exact Local.const _ _

abbrev plus : Triple := fun i j k => i+j=k
abbrev times : Triple := fun i j k => i*j=k
abbrev idx : Triple := fun i j k => addr i j=k

theorem good : Laws plus times :=
  laws_iff.mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem good_idx : law plus idx := (law_iff good).mpr (fun _ _ _ => Iff.rfl)

def isOdd (P : Type) [Preorder P] [Nonempty P] (j k : O) :=
  exO ω fun l => triple (arithName P plus) j j l ⊓ natNext l k

theorem isOdd_at (p : P) (j k : ℕ) : Local p (isOdd P j k) (2*j+1=k) :=
  (Local.exN (F := fun l => plus j j l ∧ Next l k) fun l =>
    (arith_at p plus j j l).and (next_local p l k)).cast (odd_iff good j k)

theorem checked_at (v : ℕ → Obj P) (ho : v 1 = ground P ω)
    (ha : v 17 = arithName P plus) (hm : v 18 = arithName P times) (hi : v 21 = arithName P idx)
    (p : P) : (raw v ACode.Bits.checked).atCond p := by
  simp [ACode.Bits.checked,Moore.Arithmetic.check,addZero,addNext,mulZero,mulNext,ACode.Bits.test,
    allN,exN,Moore.Arithmetic.Odd,Moore.Arithmetic.add,Moore.Arithmetic.mul,Moore.Arithmetic.zero,
    Moore.Arithmetic.next,raw,ho,ha,hm,hi,
    forallB_ground,someB_ground,ground_lt_val,ground_eq_val,PsiBool.tuple]
  refine Local.of (A := Laws plus times ∧ law plus idx) ?_ ⟨good,good_idx⟩
  refine Local.and (Local.and ?_ (Local.and ?_ (Local.and ?_ ?_))) (Local.and ?_ ?_)
  · exact Local.allN fun i => Local.allN fun j => Local.allN fun k =>
      (zero_local p j).imp ((arith_at p plus i j k).iff (Local.eqN p i k))
  · exact Local.allN fun i => Local.allN fun j => Local.allN fun a => Local.allN fun k =>
      (next_local p j a).imp ((arith_at p plus i a k).iff
        (Local.exN fun l => (arith_at p plus i j l).and (next_local p l k)))
  · exact Local.allN fun i => Local.allN fun j => Local.allN fun k =>
      (zero_local p j).imp ((arith_at p times i j k).iff (zero_local p k))
  · exact Local.allN fun i => Local.allN fun j => Local.allN fun a => Local.allN fun k =>
      (next_local p j a).imp ((arith_at p times i a k).iff
        (Local.exN fun l => (arith_at p times i j l).and (arith_at p plus l i k)))
  · exact Local.allN fun i => Local.allN fun j => Local.allN fun k =>
      (zero_local p i).imp ((arith_at p idx i j k).iff (Local.exN fun d =>
        ((isOdd_at p j d).cast (odd_iff good j d).symm).and (arith_at p plus d d k)))
  exact Local.allN fun i => Local.allN fun a => Local.allN fun j => Local.allN fun k =>
    (next_local p i a).imp ((arith_at p idx a j k).iff
      (Local.exN fun l => (arith_at p idx i j l).and (arith_at p plus l l k)))

end
end PaperII.CHFirst
