import PaperII.ACodeGraph
/-! # Bounded scan tests

Adapted from Moore.CompareCode. Slot 52 holds the row of the upper μ-cut,
slot 59 its prefix length and slot 57 the constant zero. We reuse the
height and occupied-gap tests, reversing the two inequalities in numbered.
-/
namespace Neutral.ACode.ScanSyntax
open Moore Moore.Syntax Moore.Reading.Check Moore.Bounded Moore.Bounded.Osc
open Continuum.FiniteHeight Test
def numbered : Test :=
  .and (allN 68 (.imp (.lt 68 58) (allN 70
    (.imp (scan 68 70) (.and (.lt 60 70) (occupied 70))))))
    (.and (allN 68 (.imp (.lt 68 58) (allN 69 (.imp (.lt 69 58) (allN 70
      (.imp (scan 69 70) (.imp (scan 68 70) (.eq 68 69))))))))
      (allN 70 (.imp (.lt 60 70) (.imp (occupied 70)
        (exN 68 (.and (.lt 68 58) (scan 68 70)))))))

def output : Test :=
  exN 60 (exN 61 (exN 62 (.and (start 60)
    (.and (first y 60 61) (.and (first z 60 62) (.and numbered
      (.iff (.lt 62 61) (.has 14 52 [58]))))))))

def compareTest : Test :=
  exI 52 (exI 53 (exI 54 (exI 55 (exI 56
    (.and (.has 10 50 [52]) (.and (.has 10 51 [53]) (.and (.has 11 50 [54])
      (.and (.has 12 50 [55]) (.and (.has 13 50 [56])
      (exN 59 (.and (Osc.height 52 53 59)
        (exN 57 (.and (zero 57) (allN 58 (.imp (.lt 58 59) output)))))))))))))))

set_option maxHeartbeats 750000 in
theorem output_ok {a b c : O} (ha : a < Ordinal.omega 2) (hb : b < Ordinal.omega 2)
    (hc : c < Ordinal.omega 2) (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (hv : v 2 = atOrd hc) (hva : v 3 = atOrd ha) (hvb : v 4 = atOrd hb)
    {δ j α u d w : Reading.I} {n k : ℕ} (hδ : v 50 = val δ) (hj : v 51 = val j)
    (hα : v 52 = val α) (hu : v 54 = val u) (hd : v 55 = val d) (hw : v 56 = val w)
    (hn : v 57 = num n) (hk : v 58 = num k) :
    output.eval v ↔
    let R := (witness v).graphs hc
    Output R δ j α k (R.Heights (tableOf (v 5)) δ j a u n)
      (R.Heights (tableOf (v 5)) δ j b d n) (R.Heights (tableOf (v 5)) δ j c w n) := by
  have nx (i j : ℕ) : (i < j ∧ ∀ m, i < m → j ≤ m) ↔ j = i + 1 := by
    simpa using succ_iff i j
  simp (config := {maxSteps := 110000}) [output,numbered,Osc.scan,Osc.first,
    Osc.occupied,Osc.hit,Osc.start,Osc.x,Osc.y,Osc.z,Osc.hits_raw,Bounded.succ,zero,leq,allN,exN,
    Test.eval,hm,ho,hv,hva,hvb,hδ,hj,hα,hu,hd,hw,hn,hk,an,en,num_eq,num_lt,
    Osc.hits_interp,Output,First,Reading.Scan.Occupied,Reading.Scan.Hit,
    Osc.least,nx,Osc.start_iff]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

theorem compare_ok {a b c : O} (ha : a < Ordinal.omega 2) (hb : b < Ordinal.omega 2)
    (hc : c < Ordinal.omega 2) (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (hv : v 2 = atOrd hc) (hva : v 3 = atOrd ha) (hvb : v 4 = atOrd hb)
    {δ j : Reading.I} (hδ : v 50 = val δ) (hj : v 51 = val j) :
    compareTest.eval v ↔ Compare ((witness v).graphs hc) (tableOf (v 5)) a b δ j := by
  have out (α i u r w : Reading.I) (l n k : ℕ) :
      output.eval (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update v 52 (val α)) 53 (val i))
          54 (val u)) 55 (val r)) 56 (val w)) 59 (num l)) 57 (num n)) 58 (num k)) ↔
      let R := (witness v).graphs hc
      Output R δ j α k (R.Heights (tableOf (v 5)) δ j a u n)
        (R.Heights (tableOf (v 5)) δ j b r n) (R.Heights (tableOf (v 5)) δ j c w n) := by
    let V := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update v 52 (val α)) 53 (val i))
        54 (val u)) 55 (val r)) 56 (val w)) 59 (num l)) 57 (num n)) 58 (num k)
    simpa [V,witness] using output_ok ha hb hc V (by simp [V,hm]) (by simp [V,ho])
      (by simp [V,hv]) (by simp [V,hva]) (by simp [V,hvb]) (δ := δ) (j := j)
      (α := α) (u := u) (d := r) (w := w) (n := n) (k := k) (by simp [V,hδ])
      (by simp [V,hj]) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V])
  simp [compareTest,Osc.height,look,zero,allN,exN,exI,Test.eval,hm,ho,hδ,hj,
    an,en,el,num_lt,look_ok,Compare,Height,Osc.least,out]
  simp only [Witness.graphs,witness,mem_repr]
  rfl


open Ordinal

def contains (p : ℕ) : Test :=
  allI 50 (exX 56 (.and (.has 8 50 [56]) (.eq 56 p)))

def progress (p : ℕ) : Test :=
  .and (allI 50 (allX 56 (.imp (.and (.has 8 50 [56]) (.lt 56 p))
      (exX 57 (.and (.and (.has 8 50 [57]) (.lt 57 p)) (.lt 56 57))))))
    (allI 50 (allI 51 (.imp (.lt 50 51) (exX 57
      (.and (.and (.has 8 51 [57]) (.lt 57 p))
        (allX 56 (.imp (.and (.has 8 50 [56]) (.lt 56 p)) (.lt 56 57))))))))

def extra : Test :=
  .and (contains 0) (.and (contains 3) (.and (contains 4)
    (.and (progress 0) (.and (progress 3) (.and (progress 4) (progress 2))))))

def limits : Test :=
  allI 50 (.imp (lim 50) (exI 51 (.and (.has 10 50 [51]) (.and (ladder 51)
    (exI 52 (.and (.lt 52 50)
      (allI 51 (.imp (.lt 51 50) (.imp (.lt 52 51) compareTest)))))))))

def valid : Test := .and Rows.earlier (.and extra limits)



variable {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)


include hm vc va vb in
theorem extra_ok :
    extra.eval v ↔ Extra a b ((witness v).graphs hc).node := by
  have eq {p q : O} {s t} :
      Continuum.FiniteHeight.ord (m := 1) p s = Continuum.FiniteHeight.ord q t ↔ p = q :=
    ⟨fun e => toZFSet_injective (congrArg Subtype.val e),fun e => by subst q; rfl⟩
  have ep {p : O} (hp : p < ω_ 2) (x) : pt hc x = atOrd hp ↔ x.toOrd.val = p := eq
  have em (x) : pt hc x = mu ↔ x.toOrd.val = ω₁ := eq
  simp [extra,contains,progress,allI,allX,exX,Test.eval,hm,vc,va,vb,al,ax,exx,
    pt_lt,pt_mu,pt_ord,val_lt,ep,em,Extra,Contains,Progress,Reading.proj,
    Witness.graphs,witness,mem_repr]
  rfl

include hm ho vc va vb in
theorem limits_ok :
    limits.eval v ↔
      let R := (witness v).graphs hc
      ∀ δ, Reading.Limit δ → ∃ d, R.mu δ d ∧ Ladder (tableOf (v 5)) d ∧
        ∃ t < δ, ∀ j < δ,
          t < j → Compare R (tableOf (v 5)) a b δ j := by
  have hcmp (δ d t j : Reading.I) :
      compareTest.eval (Function.update (Function.update (Function.update
        (Function.update v 50 (val δ)) 51 (val d)) 52 (val t)) 51 (val j)) ↔
        Compare ((witness v).graphs hc) (tableOf (v 5)) a b δ j := by
    let w := Function.update (Function.update (Function.update
      (Function.update v 50 (val δ)) 51 (val d)) 52 (val t)) 51 (val j)
    simpa [w,witness] using compare_ok ha hb hc w (by simp [w,hm]) (by simp [w,ho])
      (by simp [w,vc]) (by simp [w,va]) (by simp [w,vb])
      (δ := δ) (j := j) (by simp [w]) (by simp [w])
  simp [limits,allI,exI,allN,exN,lim,ladder,look,Test.eval,hm,ho,al,el,an,en,
    look_ok,val_lt,num_lt,Reading.Limit,Ladder,hcmp]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

include hm ho vc va vb in
theorem valid_ok :
    valid.eval v ↔ Valid ((witness v).graphs hc) (tableOf (v 5)) a b := by
  rw [valid,Test.eval,Rows.earlier_ok ha hb hc v hm ho vc va vb,
    Test.eval,extra_ok ha hb hc v hm vc va vb,limits_ok ha hb hc v hm ho vc va vb]
  rfl


end Neutral.ACode.ScanSyntax
