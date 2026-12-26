import Moore.Rows
import Moore.CompareCode

/-!
# The full bounded decoder

At a limit, slot 50 is the limit δ and 51 is its μ-length d. The tail
threshold occupies 52. Slot 51 is rebound to j for the comparison test,
which has no further need for the previously displayed d.
-/
namespace Moore.Bounded

open Moore.Syntax Moore.Reading.Check
open Continuum.FiniteHeight Continuum.Language
open Test Ordinal

def limits : Test :=
  allI 50 (.imp (lim 50) (exI 51 (.and (.has 10 50 [51]) (.and (ladder 51)
    (.and pres (exI 52 (.and (.lt 52 50)
      (allI 51 (.imp (.lt 51 50) (.imp (.lt 52 51) compareTest))))))))))

def valid : Test := .and Rows.earlier limits

def address : Test :=
  .and (.ordinal 2) (.and (.ordinal 3) (.and (.ordinal 4)
    (.and (.lt 0 3) (.and (.lt 3 4) (.lt 4 2)))))

def reading : Test := .and address valid

variable {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)
  (ok : Moore.Arithmetic.Valid v)

include hm ho vc va vb ok in
theorem limits_ok :
    limits.eval v ↔
      let R := (witness v).graphs hc
      ∀ δ, Reading.Limit δ → ∃ d, R.mu δ d ∧ Ladder (tableOf (v 5)) d ∧
        R.Pres (keyOf (v 7)) δ d ∧ ∃ t < δ, ∀ j < δ,
          t < j → R.Compare (tableOf (v 5)) a b δ j := by
  have hp (δ d : Reading.I) :
      pres.eval (Function.update (Function.update v 50 (val δ)) 51 (val d)) ↔
        ((witness v).graphs hc).Pres (keyOf (v 7)) δ d := by
    let w := Function.update (Function.update v 50 (val δ)) 51 (val d)
    simpa [w,witness] using pres_ok hc w (by simp [w,hm]) (by simp [w,ho])
      (ok.replace (by simp [w]) (by simp [w])) (δ := δ) (d := d) (by simp [w]) (by simp [w])
  have hcmp (δ d t j : Reading.I) :
      compareTest.eval (Function.update (Function.update (Function.update
        (Function.update v 50 (val δ)) 51 (val d)) 52 (val t)) 51 (val j)) ↔
        ((witness v).graphs hc).Compare (tableOf (v 5)) a b δ j := by
    let w := Function.update (Function.update (Function.update
      (Function.update v 50 (val δ)) 51 (val d)) 52 (val t)) 51 (val j)
    simpa [w,witness] using compare_ok ha hb hc w (by simp [w,hm]) (by simp [w,ho])
      (by simp [w,vc]) (by simp [w,va]) (by simp [w,vb])
      (δ := δ) (j := j) (by simp [w]) (by simp [w])
  simp [limits,allI,exI,allN,exN,lim,ladder,look,Test.eval,hm,ho,al,el,an,en,
    look_ok,val_lt,num_lt,Reading.Limit,Ladder,hp,hcmp]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

include hm ho vc va vb ok in
theorem valid_ok :
    valid.eval v ↔ ((witness v).graphs hc).Valid (tableOf (v 5)) a b (keyOf (v 7)) := by
  rw [valid,Test.eval,Rows.earlier_ok ha hb hc v hm ho vc va vb,
    limits_ok ha hb hc v hm ho vc va vb ok]
  simp only [Rows.filtration,Graphs.Valid,and_assoc]

theorem ordinal_slot (x : H) :
    Checks.Ord mem x ↔ ∃ i : Slot, x = atOrd i.toOrd.property := by
  constructor
  · intro h
    obtain ⟨a,hs,eq⟩ := ordinal_rep h
    have lt : a < ω_ 2 := by
      have he := Order.lt_succ_iff.mpr hs
      rw [Continuum.FiniteHeight.succ,← Cardinal.lt_ord,base,Cardinal.ord_aleph] at he
      simpa using he
    refine ⟨ToType.mk ⟨a,lt⟩,?_⟩
    rw [eq]
    apply Subtype.ext
    simp [atOrd,Continuum.FiniteHeight.ord,ToType.toOrd]
  · rintro ⟨i,rfl⟩
    exact ord_valid

include hm ho ok in
theorem reading_ok :
    reading.eval v ↔ ∃ i : Address, v 2 = atOrd i.2.2.toOrd.property ∧
      v 3 = atOrd i.1.toOrd.property ∧ v 4 = atOrd i.2.1.toOrd.property ∧
      ReadingAt (v 5) i (v 7) (witness v) := by
  rw [reading,Test.eval]
  have cmp (i : Address) (vc : v 2 = atOrd i.2.2.toOrd.property)
      (va : v 3 = atOrd i.1.toOrd.property) (vb : v 4 = atOrd i.2.1.toOrd.property) :
      (address.eval v ∧ valid.eval v) ↔ ReadingAt (v 5) i (v 7) (witness v) := by
    rw [valid_ok _ _ _ v hm ho vc va vb ok]
    simp only [address,Test.eval,hm,vc,va,vb,atOrd,mu,ord_valid,true_and,
      mem_ord,ReadingAt,and_assoc]
  constructor
  · intro h
    have e := h.1
    simp only [address,Test.eval,ordinal_slot] at e
    obtain ⟨⟨c,hc⟩,⟨a,ha⟩,⟨b,hb⟩,_⟩ := e
    exact ⟨(a,b,c),hc,ha,hb,(cmp (a,b,c) hc ha hb).mp h⟩
  · rintro ⟨i,hc,ha,hb,h⟩
    exact (cmp i hc ha hb).mpr h

end Moore.Bounded
