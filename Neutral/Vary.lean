import Neutral.DirectPFA
import Neutral.SinglePath
import Moore.Places
import Neutral.ALM
/-! Reading a different word at each limit permits a key for a
single real. This supplies the joint theorem directly from typed PFA. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
noncomputable section

def varying (C : LadderTable) (g : GoodLadder C) (t : O → Word) : Request :=
  { single C g (t 0) with word := t }

theorem address_for (h : Solves) (C : LadderTable) (g : GoodLadder C) (K : Key) :
    ∃ i, AtAddress C i K := by
  obtain ⟨t,k⟩ := Coding.targets K
  obtain ⟨a,b,c,⟨S⟩⟩ := h (varying C g t)
  refine ⟨S.key,?_⟩
  unfold AtAddress
  simp only [Solution.key,address,ToType.toOrd,OrderIso.symm_apply_apply]
  refine ⟨S.ma,S.ab,S.bc,S.ma.trans (S.ab.trans S.bc),S.chain,S.initial,S.strict,?_⟩
  intro δ l
  obtain ⟨u,v,w,z⟩ := S.indices δ l
  obtain ⟨d,e⟩ := S.tail (i := ()) (n := 0) l ⟨u,v,w,z⟩
  exact ⟨d,t _,(Check.present_iff (Check.chart_ok a b (S.chain.count δ) (S.initial δ))).mp
    (k _ u.1 u.2),e⟩

theorem Solves.psi (h : Solves) : FixedPsi := by
  intro C g r
  obtain ⟨i,e⟩ := address_for h C g (SinglePath.table r).key
  exact ⟨i,_,e,SinglePath.writes r⟩

theorem Solves.all (h : Solves) : ReadsAll := by
  intro C g r
  obtain ⟨a,b,c,⟨S⟩⟩ := h (single C g r)
  exact ⟨S.key,S.direct r (fun _ => rfl) () (fun _ l => ⟨0,l⟩)⟩

theorem Solves.joint (h : Solves) (p : Phi) (a b : Logic.Claim) :
    Syntax.Holds (Logic.first a).sentence ∧ Syntax.Holds (Logic.second b).sentence :=
  Logic.of_joint a b p h.psi h.all

theorem pfa_psi (p : PhiTree.PFA) : FixedPsi := Solves.psi (solve p)

theorem pfa_joint (p : PhiTree.PFA) (a b : Logic.Claim) :
    Syntax.Holds (Logic.first a).sentence ∧ Syntax.Holds (Logic.second b).sentence :=
  Solves.joint (solve p) p.phi a b

end
end Neutral.Compact
