import Neutral.Compress
import Neutral.Dependency
import Moore.CollapsePFA
/-! Recover the original Direct predicate, with a single constant word
on all limits of the chain. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
noncomputable section
variable {a b c : O} {R : Request}

def address (u : a < b) (v : b < c) (s : c < ω_ 2) : Address :=
  (ToType.mk ⟨a,u.trans (v.trans s)⟩,ToType.mk ⟨b,v.trans s⟩,ToType.mk ⟨c,s⟩)

theorem direct_intro {C : LadderTable} {r : Word} (l : ω₁ < a)
    (u : a < b) (v : b < c) (s : c < ω_ 2) (p : DirectAt C a b c (l.trans (u.trans v)) r) :
    Direct C (address u v s) r := by
  unfold Direct
  simp only [address,ToType.toOrd,OrderIso.symm_apply_apply]
  exact ⟨l,u,v,l.trans (u.trans v),p⟩

namespace Solution
variable (S : Solution R a b c)

def key := address S.ab S.bc S.small

theorem tail {δ : I} (l : Limit δ) {i : R.J} {n : ℕ}
    (h : i ∈ R.live a b (S.chain.node δ) n) :
    LadderAt (R.D i) (otp (S.chain.node δ) ω₁) ∧
      ∃ t < δ, ∀ j < δ, t < j →
        Pass (R.D i) a b (S.ma.trans (S.ab.trans S.bc)) (S.chain.node j) (S.chain.node δ) (R.word (otp (S.chain.node δ) ω₁)) := by
  obtain ⟨t,u,v⟩ := S.above δ l n
  exact ⟨(R.family a b _ n).mu.good ⟨i,h⟩,t,u,fun j m b => v j m b i h⟩

theorem direct (r : Word) (const : ∀ η, R.word η = r) (i : R.J) (h : ∀ η, ValidIndex η → ∃ n, i ∈ R.slot η n) :
    Direct (R.D i) S.key r := by
  apply direct_intro S.ma S.ab S.bc S.small
  refine ⟨S.chain,S.initial,S.strict,?_⟩
  intro δ l
  obtain ⟨m,u,v,w⟩ := S.indices δ l
  obtain ⟨k₀,p⟩ := h _ m
  obtain ⟨k₁,q⟩ := h _ u
  obtain ⟨k₂,z⟩ := h _ v
  obtain ⟨k₃,s⟩ := h _ w
  rw [← const (otp (S.chain.node δ) ω₁)]
  exact S.tail (i := i) (n := max (max k₀ k₁) (max k₂ k₃)) l
    ⟨R.more _ (by omega) p,R.more _ (by omega) q,R.more _ (by omega) z,R.more _ (by omega) s⟩
end Solution

def single (C : LadderTable) (g : GoodLadder C) (r : Word) : Request where
  J := Unit
  D _ := C
  word _ := r
  slot η _ := { _i | ValidIndex η }
  more _ := monotone_const
  row := by
    intro η _ ι e h
    have ok (i : ι) : LadderAt C η := g η (h i).1 (h i).2
    refine ⟨ok,fun n => (finite_singleton (C η n)).subset ?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact mem_singleton _
    · intro ξ l
      by_cases a : Nonempty ι
      · obtain ⟨i⟩ := a
        obtain ⟨n,u⟩ := (ok i).2.2 ξ l
        exact ⟨n,fun _ => u⟩
      · exact ⟨0,fun j => (a ⟨j⟩).elim⟩

theorem reads_all (h : PhiTree.PFA) : ReadsAll := by
  intro C g r
  obtain ⟨a,b,c,⟨S⟩⟩ := solve h (single C g r)
  exact ⟨S.key,S.direct r (fun _ => rfl) () (fun _ l => ⟨0,l⟩)⟩

theorem joint (h : PhiTree.PFA) (ψ : FixedPsi) (a b : Logic.Claim) :
    Syntax.Holds (Logic.first a).sentence ∧ Syntax.Holds (Logic.second b).sentence :=
  Logic.of_joint a b h.phi ψ (reads_all h)

theorem first (h : PhiTree.PFA) (a : Logic.Claim) : Syntax.Holds (Logic.first a).sentence := by
  change (Logic.first a).TrueIn
  simp only [Logic.first, Logic.leftSentence,Logic.Claim.conjunction_ok,Logic.Claim.disjunction_ok,
    Logic.phi_ok,Dependency.d_ok]
  exact .inr ⟨h.phi,(reads_all h).dep⟩

end
end Neutral.Compact
