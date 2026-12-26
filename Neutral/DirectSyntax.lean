import Neutral.DirectGraph
/-! Direct-word variant of Moore.FilterCode. The comparison at every
limit uses the very same word, stored in slot 23. -/
namespace Neutral.DirectSyntax
open Moore Moore.Syntax Moore.Reading.Check Moore.Bounded
open Continuum.FiniteHeight Continuum.Language
open Moore.Bounded.Test Ordinal
noncomputable section

def real (x : H) : Word := Pred.data x firstLimit
theorem real_onto (r : Word) : ∃ x, real x = r := by
  obtain ⟨x,hx⟩ := Pred.data_onto (fun _ => r)
  exact ⟨x,congrFun hx firstLimit⟩

def Located (t : H) (i : Address) (r : Word) (w : Witness) :=
  ω₁ < i.1.toOrd.val ∧ i.1.toOrd.val < i.2.1.toOrd.val ∧
    i.2.1.toOrd.val < i.2.2.toOrd.val ∧
    DirectGraph.Valid (w.graphs i.2.2.toOrd.property) (tableOf t) i.1.toOrd.val i.2.1.toOrd.val r

theorem located_iff {C : Reading.LadderTable} {t : H} {i : Address} {r : Word}
    (e : tableOf t = table C) : (∃ w, Located t i r w) ↔ Direct C i r := by
  constructor
  · rintro ⟨w,h,j,k,hv⟩
    rw [e] at hv
    exact ⟨h,j,k,_,(DirectGraph.direct_iff (h.trans (j.trans k))).mpr ⟨_,hv⟩⟩
  · rintro ⟨h,j,k,hc,d⟩
    obtain ⟨G,g⟩ := (DirectGraph.direct_iff hc).mp d
    obtain ⟨w,rfl⟩ := graphs_onto i.2.2.toOrd.property G
    rw [← e] at g
    exact ⟨w,h,j,k,g⟩

def limits : Test :=
  allI 50 (.imp (lim 50) (exI 51 (.and (.has 10 50 [51]) (.and (ladder 51)
    (.and (allN 59 (.iff (.has 14 50 [59]) (Pred.cell 23 1 59))) (exI 52 (.and (.lt 52 50)
      (allI 51 (.imp (.lt 51 50) (.imp (.lt 52 51) compareTest))))))))))

def valid : Test := .and Rows.earlier limits

def reading : Test := .and address valid

variable {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)


include hm ho vc va vb in
theorem limits_ok :
    limits.eval v ↔
      let R := (witness v).graphs hc
      ∀ δ, Reading.Limit δ → ∃ d, R.mu δ d ∧ Ladder (tableOf (v 5)) d ∧
        (∀ k, R.bit δ k ↔ real (v 23) k = true) ∧ ∃ t < δ, ∀ j < δ,
          t < j → R.Compare (tableOf (v 5)) a b δ j := by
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
    look_ok,val_lt,num_lt,Reading.Limit,Ladder,hcmp,Pred.cell]
  simp only [Witness.graphs,witness,mem_repr,real,← Pred.data_true,← omega_val,look_ok]
  rfl

include hm ho vc va vb in
theorem valid_ok :
    valid.eval v ↔ DirectGraph.Valid ((witness v).graphs hc) (tableOf (v 5)) a b (real (v 23)) := by
  rw [valid,Test.eval,Rows.earlier_ok ha hb hc v hm ho vc va vb,
    limits_ok ha hb hc v hm ho vc va vb]
  rfl


include hm ho in
theorem reading_ok :
    reading.eval v ↔ ∃ i : Address, v 2 = atOrd i.2.2.toOrd.property ∧
      v 3 = atOrd i.1.toOrd.property ∧ v 4 = atOrd i.2.1.toOrd.property ∧
      Located (v 5) i (real (v 23)) (witness v) := by
  rw [reading,Test.eval]
  have cmp (i : Address) (vc : v 2 = atOrd i.2.2.toOrd.property)
      (va : v 3 = atOrd i.1.toOrd.property) (vb : v 4 = atOrd i.2.1.toOrd.property) :
      (address.eval v ∧ valid.eval v) ↔ Located (v 5) i (real (v 23)) (witness v) := by
    rw [valid_ok _ _ _ v hm ho vc va vb]
    simp only [address,Test.eval,hm,vc,va,vb,atOrd,mu,ord_valid,true_and,
      mem_ord,Located,and_assoc]
  constructor
  · intro h
    have e := h.1
    simp only [address,Test.eval,ordinal_slot] at e
    obtain ⟨⟨c,hc⟩,⟨a,ha⟩,⟨b,hb⟩,_⟩ := e
    exact ⟨(a,b,c),hc,ha,hb,(cmp (a,b,c) hc ha hb).mp h⟩
  · rintro ⟨i,hc,ha,hb,h⟩
    exact (cmp i hc ha hb).mpr h


end
end Neutral.DirectSyntax
