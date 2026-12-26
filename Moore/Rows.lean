import Moore.LadderCode

/-!
The node, rank, enumeration and scan graphs. Variables above slot 49
are bound locally. The nine witnesses use slots 8 through 16.
-/
namespace Moore.Bounded.Rows
open Moore.Syntax Moore.Reading.Check
open Continuum.FiniteHeight
open Test Ordinal

set_option maxHeartbeats 1600000

variable {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
variable (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) (vc : v 2 = atOrd hc)
variable (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb)

def total9 : Test :=
  (allI 50 (allX 51 (exI 60 (.and (.has 9 50 [51,60]) (allI 61 (.imp (.has 9 50 [51,61]) (.eq 61 60)))))))
def total10 : Test :=
  (allI 50 (exI 60 (.and (.has 10 50 [60]) (allI 61 (.imp (.has 10 50 [61]) (.eq 61 60))))))
def total11 : Test :=
  (allI 50 (exI 60 (.and (.has 11 50 [60]) (allI 61 (.imp (.has 11 50 [61]) (.eq 61 60))))))
def total12 : Test :=
  (allI 50 (exI 60 (.and (.has 12 50 [60]) (allI 61 (.imp (.has 12 50 [61]) (.eq 61 60))))))
def total13 : Test :=
  (allI 50 (exI 60 (.and (.has 13 50 [60]) (allI 61 (.imp (.has 13 50 [61]) (.eq 61 60))))))
def total15 : Test :=
  (allI 50 (allN 51 (exI 60 (.and (.has 15 50 [51,60]) (allI 61 (.imp (.has 15 50 [51,61]) (.eq 61 60)))))))
def total16 : Test :=
  (allI 50 (allI 51 (allN 52 (allN 53 (exN 60 (.and (.has 16 50 [51,52,53,60]) (allN 61 (.imp (.has 16 50 [51,52,53,61]) (.eq 61 60)))))))))

def wellFormed : Test := (.and total9 (.and total10 (.and total11 (.and total12 (.and total13 (.and total15 total16))))))

include hm ho vc in
theorem wellFormed_ok :
    wellFormed.eval v ↔ ((witness v).graphs hc).WellFormed := by
  simp (config := {maxSteps := 160000}) [wellFormed,total9,total10,total11,total12,total13,total15,total16,
    allI,allN,allX,exI,exN,Test.eval,hm,ho,vc,al,an,ax,el,en,
    val_inj.eq_iff,num_eq,Graphs.WellFormed,Total,Prod.forall,
    Witness.graphs,witness,mem_repr]
  rfl

def segment (k d : ℕ) : Test :=
  .and (allX 56 (.imp (.and (.has 8 50 [56]) (.lt 56 k)) (allI 58 (.imp (.has 9 50 [56,58]) (.lt 58 d)))))
    (.and (allX 56 (.imp (.and (.has 8 50 [56]) (.lt 56 k)) (allX 57 (.imp (.and (.has 8 50 [57]) (.lt 57 k)) (allI 58 (allI 59 (.imp (.has 9 50 [56,58]) (.imp (.has 9 50 [57,59]) (.iff (.lt 56 57) (.lt 58 59))))))))))
      (allI 58 (.imp (.lt 58 d) (exX 56 (.and (.and (.has 8 50 [56]) (.lt 56 k)) (.has 9 50 [56,58])))))) 

def rows : Test :=
  (allI 50 (exI 51 (exI 52 (exI 53 (exI 54 (.and (.has 10 50 [51]) (.and (.has 11 50 [52]) (.and (.has 12 50 [53]) (.and (.has 13 50 [54]) (.and 
     (segment 0 51) (.and (segment 3 52) (.and (segment 4 53) (.and (segment 2 54) 
       (allX 56 (.imp (.lt 56 0) (.iff (.has 8 50 [56]) (.lt 56 51)))))))))))))))))

include hm vc va vb in
theorem rows_ok :
    rows.eval v ↔ ∀ i, ((witness v).graphs hc).Row a b i := by
  simp (config := {maxSteps := 150000}) [rows,segment,allX,allI,exX,exI,Test.eval,
    hm,vc,va,vb,al,ax,el,exx,pt_lt,pt_val,pt_mu,pt_ord,val_lt,Graphs.Row,
    Graphs.Segment,Reading.proj,Witness.graphs,witness,mem_repr]
  rfl

def increase : Test := (allI 50 (allI 51 (.imp (.lt 50 51) (allI 52 (allI 53 (.imp (.has 10 50 [52]) (.imp (.has 10 51 [53]) (.lt 52 53))))))))
def mono : Test := (allI 50 (allI 51 (.imp (leq 50 51) (allX 56 (.imp (.has 8 50 [56]) (.has 8 51 [56]))))))
def covers : Test := (allX 56 (exI 50 (.has 8 50 [56])))
def continuous : Test :=
  (allI 50 (.imp (lim 50) (allX 56 (.imp (.has 8 50 [56]) (exI 51 (.and (.lt 51 50) (.has 8 51 [56])))))))

def earlier := wellFormed.and (rows.and (increase.and (mono.and (covers.and continuous))))

def filtration (a b : O) {c : O} (G : Graphs c) : Prop :=
  G.WellFormed ∧ (∀ i, G.Row a b i) ∧
  (∀ i j, i < j → ∀ p q, G.mu i p → G.mu j q → p < q) ∧
  (∀ i j, i ≤ j → ∀ x, x ∈ G.node i → x ∈ G.node j) ∧
  (∀ x, ∃ i, x ∈ G.node i) ∧
  ∀ δ, Reading.Limit δ → ∀ x ∈ G.node δ, ∃ i < δ, x ∈ G.node i

include hm ho vc va vb in
theorem earlier_ok :
    earlier.eval v ↔ filtration a b ((witness v).graphs hc) := by
  rw [earlier,Test.eval,Test.eval,wellFormed_ok hc v hm ho vc,rows_ok ha hb hc v hm vc va vb,
    filtration]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  simp [increase,mono,covers,continuous,lim,leq,allI,exI,allX,Test.eval,hm,vc,
    al,ax,el,val_lt,Reading.Limit,Witness.graphs,witness,mem_repr]
  rfl

end Moore.Bounded.Rows

