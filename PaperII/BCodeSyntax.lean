import PaperII.BCodeData

/-! # The bounded output checks for B

Slots 17 and 18 are addition and multiplication. Slots 20 through 22
are word length, bits and diagram reals. Slot 23 lists earlier indices,
and slot 24 assigns ordinal elements to the natural-number labels.
-/
namespace Neutral.BCode
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Neutral.ACode Ordinal Set Continuum.FiniteHeight
open scoped Classical
noncomputable section

def jAt (n i : ℕ) : Test := .has 23 50 [n,i]
def xAt (n x : ℕ) : Test := .has 24 50 [n,x]
def nodeAt (i x : ℕ) : Test := .has 8 i [x]

def totalJ : Test := allN 52 (exI 53 (.and (jAt 52 53)
    (allI 54 (.imp (jAt 52 54) (.eq 54 53)))))
def totalX : Test := allN 52 (exX 53 (.and (xAt 52 53)
    (allX 54 (.imp (xAt 52 54) (.eq 54 53)))))
def below : Test := allN 52 (allI 53 (.imp (jAt 52 53) (.lt 53 51)))
def increasing : Test := allN 52 (allN 53 (.imp (.lt 52 53)
    (allI 54 (allI 55 (.imp (jAt 52 54) (.imp (jAt 53 55) (.lt 54 55)))))))
def cofinal : Test := allI 52 (.imp (.lt 52 51) (exN 53
    (exI 54 (.and (jAt 53 54) (.lt 52 54)))))
def covers : Test := allX 52 (.imp (nodeAt 51 52) (exN 53 (xAt 53 52)))
def inside : Test := allN 52 (allX 53 (.imp (xAt 52 53) (nodeAt 51 53)))
def named (n y : ℕ) : Test := allX 55 (.imp (xAt n 55) (.eq 55 y))
def constants : Test := exN 52 (.and (Bounded.zero 52)
    (exN 53 (.and (Bounded.succ 52 53) (exN 54 (.and (Bounded.succ 53 54)
      (.and (named 52 0) (.and (named 53 3) (named 54 4))))))))

def query (k : ℕ) : Test := exN 58
    (.and (Moore.Arithmetic.pairing 52 k 58) (Pred.cell 22 50 58))
def evenBit : Test := exN 56 (.and (Moore.Arithmetic.add 53 53 56) (query 56))
def oddBit : Test := exN 56 (.and (Moore.Arithmetic.add 53 53 56)
    (exN 57 (.and (Bounded.succ 56 57) (query 57))))
def orderBits : Test := allN 52 (allN 53 (allX 54 (allX 55
    (.imp (xAt 52 54) (.imp (xAt 53 55) (.iff (.lt 54 55) evenBit))))))
def memberBits : Test := allN 52 (allN 53 (allX 54 (allI 55
    (.imp (xAt 52 54) (.imp (jAt 53 55) (.iff (nodeAt 55 54) oddBit))))))

def numbers : Test := (lim 51).and
    ((exI 52 (.and (.has 10 51 [52]) (.lt 50 52))).and (totalJ.and
    (totalX.and (below.and (increasing.and (cofinal.and (covers.and
    (inside.and (constants.and (orderBits.and memberBits))))))))))

def drawing : Test := allI 50 (.imp (lim 50) (exI 51 numbers))

variable {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)
  (ok : Moore.Arithmetic.Valid v)

theorem label_ok (t : H) (i : I) (j : ℕ) (x : c.ToType) :
    Has t (val i) [num j,pt hc x] ↔ label hc t i j x := by
  rw [label,mem_repr]
  rfl

theorem graph_ok (hc : c < ω_ 2) (i : I) (x : c.ToType) :
    Has (v 8) (val i) [pt hc x] ↔ x ∈ ((witness v).graphs hc).node i := by
  simp only [Witness.graphs,witness,Set.mem_ofPred_eq,mem_repr]
  rfl

variable {δ ν : I} (hd : v 50 = val δ) (hv : v 51 = val ν)

include ho hd ok in
theorem bits_ok {i n : ℕ} (hi : v 52 = num i) (hn : v 53 = num n) :
    (evenBit.eval v ↔ Pred.data (v 22) δ (Nat.pair i (n+n)) = true) ∧
    (oddBit.eval v ↔ Pred.data (v 22) δ (Nat.pair i (n+n+1)) = true) := by
  have pair := Check.Arithmetic.pairing_iff ok
  unfold Check.Arithmetic.Pairing at pair
  have plus := (Check.Arithmetic.laws_iff.mp ok).1
  simp [plus] at pair
  have next := Bounded.succ_iff
  simp only [not_lt] at next
  simp [evenBit,oddBit,query,Pred.cell,Moore.Arithmetic.add,Moore.Arithmetic.pairing,
    Moore.Arithmetic.mul,Bounded.succ,leq,exN,allN,Test.eval,ho,hd,hi,hn,
    an,en,num_lt,Moore.Arithmetic.has_iff,look_ok,← Pred.data_true,next,pair,plus]

set_option maxHeartbeats 1800000 in
include hm ho vc va vb hd hv ok in
theorem numbers_ok :
    numbers.eval v ↔ Numbers a b ((witness v).graphs hc) (Pred.data (v 22) δ) δ ν
      (tableOf (v 23) δ) (label hc (v 24) δ) := by
  have eq {p q : O} {s t} :
      Continuum.FiniteHeight.ord (m := 1) p s = Continuum.FiniteHeight.ord q t ↔ p = q :=
    ⟨fun e => toZFSet_injective (congrArg Subtype.val e),fun e => by subst q; rfl⟩
  have ep {p : O} (hp : p < ω_ 2) (x) : pt hc x = atOrd hp ↔ x.toOrd.val = p := eq
  have em (x) : pt hc x = mu ↔ x.toOrd.val = ω₁ := eq
  have eb (i n : ℕ) (x y : H) :
      evenBit.eval (Function.update (Function.update (Function.update
        (Function.update v 52 (num i)) 53 (num n)) 54 x) 55 y) ↔
        Pred.data (v 22) δ (Nat.pair i (n+n)) = true := by
    let w := Function.update (Function.update (Function.update
        (Function.update v 52 (num i)) 53 (num n)) 54 x) 55 y
    simpa [w] using (bits_ok w (by simp [w,ho]) (ok.replace (by simp [w]) (by simp [w]))
      (δ := δ) (by simp [w,hd]) (i := i) (n := n) (by simp [w]) (by simp [w])).1
  have ob (i n : ℕ) (x y : H) :
      oddBit.eval (Function.update (Function.update (Function.update
        (Function.update v 52 (num i)) 53 (num n)) 54 x) 55 y) ↔
        Pred.data (v 22) δ (Nat.pair i (n+n+1)) = true := by
    let w := Function.update (Function.update (Function.update
        (Function.update v 52 (num i)) 53 (num n)) 54 x) 55 y
    simpa [w] using (bits_ok w (by simp [w,ho]) (ok.replace (by simp [w]) (by simp [w]))
      (δ := δ) (by simp [w,hd]) (i := i) (n := n) (by simp [w]) (by simp [w])).2
  have next := Bounded.succ_iff
  simp only [not_lt] at next
  have zero' := Bounded.zero_iff
  simp only [not_lt] at zero'
  simp [numbers,lim,totalJ,totalX,below,increasing,cofinal,covers,inside,constants,
    named,orderBits,memberBits,xAt,jAt,nodeAt,Bounded.zero,Bounded.succ,leq,
    allI,allN,allX,exI,exN,exX,Test.eval,hm,ho,vc,va,vb,hd,hv,al,an,ax,el,en,exx,
    val_inj.eq_iff,num_lt,val_lt,pt_lt,pt_eq,look_ok,ep,em,eb,ob,next,zero',
    Numbers,Total,Limit]
  simp only [Witness.graphs,witness,label,mem_repr,and_assoc]
  intros
  rfl

include hm ho vc va vb ok in
theorem drawing_ok :
    drawing.eval v ↔ Draw a b ((witness v).graphs hc) hc (Pred.data (v 22)) (v 23) (v 24) := by
  have cell (d i : I) :
      numbers.eval (Function.update (Function.update v 50 (val d)) 51 (val i)) ↔
      Numbers a b ((witness v).graphs hc) (Pred.data (v 22) d) d i
        (tableOf (v 23) d) (label hc (v 24) d) := by
    let w := Function.update (Function.update v 50 (val d)) 51 (val i)
    simpa [w,witness] using numbers_ok ha hb hc w (by simp [w,hm]) (by simp [w,ho])
      (by simp [w,vc]) (by simp [w,va]) (by simp [w,vb])
      (ok.replace (by simp [w]) (by simp [w])) (δ := d) (ν := i) (by simp [w]) (by simp [w])
  simp [drawing,lim,allI,exI,Test.eval,hm,al,el,val_lt,Limit,cell,Draw]

end
end Neutral.BCode
