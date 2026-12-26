import PaperII.BCodeBase
import PaperII.ACodeScan

/-! # Presenting good input filtrations for B -/
namespace Neutral.BCode
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Neutral.ACode Ordinal Set Continuum.FiniteHeight
open scoped Classical
noncomputable section

variable {a b c : O} {F : Chain c.ToType} {R : Graphs c}

def GoodGraphs (a b : O) {c : O} (R : Graphs c) : Prop :=
  (ω₁ < a ∧ a < b ∧ b < c) ∧ Rows.filtration a b R ∧ Extra a b R.node

def RepresentsChain (a b : O) {c : O} (R : Graphs c) (F : Chain c.ToType) : Prop :=
  Good a b c F ∧ R.node = F.node ∧ ∀ i d, R.mu i d ↔ cut (F.node i) = d

theorem GoodGraphs.rep (h : GoodGraphs a b R) : ∃ F, RepresentsChain a b R F := by
  obtain ⟨w,rfl⟩ := Graphs.exists_encode h.2.1.1
  obtain ⟨cuts,h,extra⟩ := h
  simp only [Rows.filtration,Graphs.encode_wf,Graphs.row_iff,true_and] at h
  simp [Graphs.encode] at h
  obtain ⟨cr,inc,m,cover,cont⟩ := h
  let F : Chain c.ToType := ⟨w.node,fun i j hij _ hx => m i j hij _ hx,
    fun i => (cr i).count,cover,cont⟩
  refine ⟨F,⟨cuts,fun i => (cr i).initial,?_,extra⟩,rfl,?_⟩
  · intro i j hij
    exact (cr i).mu.length.trans_lt
      ((show (w.data i).mu.toOrd.val < (w.data j).mu.toOrd.val from
        ToType.mk.symm.strictMono (inc i j hij)).trans_eq (cr j).mu.length.symm)
  · intro i d
    have e : cut (F.node i) = (w.data i).mu := ToType.mk.symm.injective
      (Subtype.ext ((cut_val (cr i).initial).trans (cr i).mu.length))
    rw [e]; rfl

theorem GoodGraphs.exists_graphs (h : Good a b c F) :
    ∃ R, GoodGraphs a b R ∧ RepresentsChain a b R F := by
  let D (i : I) := chart a b (F.node i)
  have ok (i) : Correct a b (F.node i) (D i) := chart_ok a b (F.count i) (h.init i)
  let w : Certificate c := ⟨F.node,D,fun _ _ => false,fun i _ => i,fun _ _ _ i => i⟩
  refine ⟨Graphs.encode w,⟨h.cuts,?_,h.extra⟩,h,rfl,?_⟩
  · simp only [Rows.filtration,Graphs.encode_wf,Graphs.row_iff,true_and]
    simp [Graphs.encode]
    refine ⟨ok,?_,fun _ _ hij _ hx => F.mono hij hx,F.cover,F.cont⟩
    intro i j hij
    have ht : otp (F.node i) ω₁ < otp (F.node j) ω₁ := h.inc hij
    rw [(ok i).mu.length,(ok j).mu.length] at ht
    exact ToType.mk.symm.lt_iff_lt.mp ht
  · intro i d
    have e : cut (F.node i) = (D i).mu := ToType.mk.symm.injective
      (Subtype.ext ((cut_val (h.init i)).trans (ok i).mu.length))
    rw [e]; rfl

def guardB : Test := .and guard (.and address (.and Rows.earlier ScanSyntax.extra))

variable (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
  (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)

include hm ho vc va vb in
theorem guardB_ok : guardB.eval v ↔
    IsTable (tableOf (v 5)) ∧ GoodGraphs a b ((witness v).graphs hc) := by
  rw [guardB,Test.eval,guard_ok v hm ho,Test.eval,Test.eval,
    Rows.earlier_ok ha hb hc v hm ho vc va vb,ScanSyntax.extra_ok ha hb hc v hm vc va vb]
  simp only [address,Test.eval,hm,vc,va,vb,atOrd,mu,ord_valid,true_and,mem_ord,GoodGraphs]

theorem guardB_types (h : guardB.eval v) :
    ∃ i : Address, v 2 = atOrd i.2.2.toOrd.property ∧
      v 3 = atOrd i.1.toOrd.property ∧ v 4 = atOrd i.2.1.toOrd.property := by
  have e := h.2.1
  simp only [address,Test.eval,ordinal_slot] at e
  obtain ⟨⟨c,hc⟩,⟨a,ha⟩,⟨b,hb⟩,_⟩ := e
  exact ⟨(a,b,c),hc,ha,hb⟩

end
end Neutral.BCode
