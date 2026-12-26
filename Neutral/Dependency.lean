import Neutral.EvalTruth
import Neutral.PredU

/-! The D sentence. Arithmetic tables are universally quantified and
guarded. Existence of correct tables is proved in the reverse translation.
Finite slots are variable names, with no constant beyond μ. -/
namespace Neutral.Dependency
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Moore.Bounded.Test Continuum.FiniteHeight Continuum.Language
open Neutral.EvalSyntax
noncomputable section

abbrev InD := Option (Fin 13) → H
abbrev OutD := Fin 17 → H
abbrev SlotD := Unit ⊕ Option (Fin 13) ⊕ Fin 17

def vars : ℕ → SlotD
  | 1 => .inr (.inl none)
  | 5 => .inr (.inl (some 0))
  | 6 => .inr (.inl (some 1))
  | 17 => .inr (.inl (some 2))
  | 18 => .inr (.inl (some 3))
  | 20 => .inr (.inl (some 4))
  | 21 => .inr (.inl (some 5))
  | 22 => .inr (.inl (some 6))
  | 28 => .inr (.inl (some 7))
  | 30 => .inr (.inl (some 8))
  | 31 => .inr (.inl (some 9))
  | 32 => .inr (.inl (some 10))
  | 33 => .inr (.inl (some 11))
  | 34 => .inr (.inl (some 12))
  | 2 => .inr (.inr 0)
  | 3 => .inr (.inr 1)
  | 4 => .inr (.inr 2)
  | 8 => .inr (.inr 3)
  | 9 => .inr (.inr 4)
  | 10 => .inr (.inr 5)
  | 11 => .inr (.inr 6)
  | 12 => .inr (.inr 7)
  | 13 => .inr (.inr 8)
  | 14 => .inr (.inr 9)
  | 15 => .inr (.inr 10)
  | 16 => .inr (.inr 11)
  | 23 => .inr (.inr 12)
  | 24 => .inr (.inr 13)
  | 25 => .inr (.inr 14)
  | 26 => .inr (.inr 15)
  | 27 => .inr (.inr 16)
  | _ => .inl ()

abbrev vals (u : InD) (e : OutD) : Env := env u e ∘ vars

def pre : Bounded.Test :=
  .and guard (.and Moore.Arithmetic.check (.and pairTest (.and tagTest
    (.and Pred.total Pred.rawTest))))

def post : Bounded.Test :=
  .and DirectSyntax.reading (.and (.lt 24 0) (.and (lim 24)
    (.and (functionTest 25) (.and (functionTest 26)
      (.and EvalSyntax.valid (.and truth roots))))))

def sentence : Sentence (Fin 13) (Fin 17) :=
  ⟨.imp (.omega (vars 1)) ((pre.imp post).compile vars)⟩

def Pre (u : InD) : Prop :=
  let v := vals u (fun _ => mu)
  IsTable (tableOf (v 5)) ∧ Moore.Arithmetic.Valid v ∧ Pairs (v 28) ∧ Tags v ∧
    (∃ len, Pred.Length (v 20) len) ∧ Pred.Raw v

theorem pre_ok (u : InD) (e : OutD) (o : u none = zeroHeight 1) :
    pre.eval (vals u e) ↔ Pre u := by
  let v := vals u e
  have h : v 1 = zeroHeight 1 := o
  have m : v 0 = mu := rfl
  change pre.eval v ↔ _
  simp only [pre,Bounded.Test.eval,guard_ok v m h,Moore.Arithmetic.check_eval h,
    tag_ok v h,Pred.total_ok v m h,Pred.raw_ok v m h]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro a
  rw [pair_ok v h a]
  rfl

theorem matrix_iff (u : InD) (e : OutD) :
    sentence.matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 → Pre u → post.eval (vals u e)) := by
  unfold sentence
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff,Bounded.Test.compile_ok,Bounded.Test.eval]
  apply forall_congr'
  intro o
  exact imp_congr (pre_ok u e o) Iff.rfl

theorem limit_check (v : Env) (m : v 0 = mu) {δ : I} (d : v 24 = val δ) :
    (lim 24).eval v ↔ AtLimit δ := by
  simp [lim,allI,exI,Bounded.Test.eval,Function.update,m,d,el,al,val_lt,
    Neutral.AtLimit,←limit_iff,Limit]

theorem post_sound (u : InD) (o : u none = zeroHeight 1) (p : Pre u) (e : OutD)
    {C : LadderTable} (t : tableOf (u (some 0)) = table C) (b : post.eval (vals u e)) :
    ∃ δ, Neutral.AtLimit δ ∧ ∃ i, Output C (past (Pred.data (u (some 1))) δ) i
      (Pred.data (u (some 1)) δ) := by
  let v := vals u e
  have m : v 0 = mu := rfl
  have h : v 1 = zeroHeight 1 := o
  have ta : Tags v := p.2.2.2.1
  have pa : Pairs (v 28) := p.2.2.1
  have a : Moore.Arithmetic.Valid v := p.2.1
  have tc : tableOf (v 5) = table C := t
  change post.eval v at b
  simp only [post,Bounded.Test.eval,DirectSyntax.reading_ok v m h,m,val_range,
    function_ok v m h 25 (by decide),function_ok v m h 26 (by decide)] at b
  obtain ⟨⟨i,_,_,_,loc⟩,⟨δ,d⟩,l,⟨w,hw⟩,⟨ρ,hρ⟩,vv,tr,rt⟩ := b
  refine ⟨δ,(limit_check v m d.symm).mp l,i,DirectSyntax.real (v 23),
    (DirectSyntax.located_iff tc).mp ⟨_,loc⟩,w,ρ,DirectSyntax.real (v 27),?_,?_,?_⟩
  · exact (valid_ok v m h ta pa d.symm hw hρ).mp vv
  · exact (truth_ok v m h ta pa d.symm hw tc).mp tr
  · exact (roots_ok v h d.symm a).mp rt

theorem post_complete (u : InD) (o : u none = zeroHeight 1) (p : Pre u)
    {C : LadderTable} (tc : tableOf (u (some 0)) = table C) {δ : I} (l : Neutral.AtLimit δ)
    {i : Address} (out : Output C (past (Pred.data (u (some 1))) δ) i
      (Pred.data (u (some 1)) δ)) : ∃ e, post.eval (vals u e) := by
  obtain ⟨r,dr,w,ρ,t,ok,tr,rt⟩ := out
  obtain ⟨s,loc⟩ := (DirectSyntax.located_iff tc).mpr dr
  obtain ⟨rc,hr⟩ := DirectSyntax.real_onto r
  obtain ⟨tt,ht⟩ := DirectSyntax.real_onto t
  obtain ⟨z,hz⟩ := names_onto w
  obtain ⟨b,hb⟩ := names_onto ρ
  let e : OutD := ![atOrd i.2.2.toOrd.property,atOrd i.1.toOrd.property,atOrd i.2.1.toOrd.property,
    s.node,s.rank,s.mu,s.first,s.second,s.last,s.bit,s.enum,s.scan,rc,val δ,z,b,tt]
  let v := vals u e
  have m : v 0 = mu := rfl
  have h : v 1 = zeroHeight 1 := o
  have d : v 24 = val δ := rfl
  have ta : Tags v := p.2.2.2.1
  have pa : Pairs (v 28) := p.2.2.1
  have a : Moore.Arithmetic.Valid v := p.2.1
  have tc' : tableOf (v 5) = table C := tc
  have hw : Names (v 25) w := hz
  have hρ : Names (v 26) ρ := hb
  have er : DirectSyntax.real (v 23) = r := hr
  have et : DirectSyntax.real (v 27) = t := ht
  refine ⟨e,?_⟩
  change post.eval v
  simp only [post,Bounded.Test.eval,DirectSyntax.reading_ok v m h,m,val_range,
    function_ok v m h 25 (by decide),function_ok v m h 26 (by decide),
    limit_check v m d,valid_ok v m h ta pa d hw hρ,truth_ok v m h ta pa d hw tc',
    roots_ok v h d a,er,et]
  exact ⟨⟨i,rfl,rfl,rfl,loc⟩,⟨δ,rfl⟩,l,⟨w,hw⟩,⟨ρ,hρ⟩,ok,tr,rt⟩

theorem sentence_iff : Holds sentence ↔ Neutral.D := by
  constructor
  · intro hs C g X f z hpred
    obtain ⟨t,ht,ok⟩ := represent_table C
    obtain ⟨x,rfl⟩ := Pred.data_onto X
    obtain ⟨len,bits,rfl⟩ := Pred.word_onto f
    obtain ⟨z',rfl⟩ := Pred.data_onto z
    obtain ⟨f',rfl⟩ := Pred.data_onto bits
    obtain ⟨l,hl⟩ := Pred.length_onto len
    obtain ⟨p,m,ha⟩ := Check.Arithmetic.laws_exist
    obtain ⟨q,hq⟩ := pairs_exist
    let u : InD := Matrix.add ![t,x,p,m,l,f',z',q,num 0,num 1,num 2,num 3,num 4] (zeroHeight 1)
    let v := vals u (fun _ => mu)
    have a : Moore.Arithmetic.Valid v := ha
    have pr : Pre u := ⟨ok.mpr g,a,hq,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨len,hl⟩,
      (Pred.raw_iff (v := v) g ht hl a).mpr hpred⟩
    obtain ⟨e,he⟩ := hs u
    exact post_sound u rfl pr e ht ((matrix_iff u e).mp he rfl pr)
  · intro hd u
    by_cases h : u none = zeroHeight 1 ∧ Pre u
    · obtain ⟨o,pr⟩ := h
      obtain ⟨C,g,ht⟩ := pr.1.realize
      obtain ⟨len,hl⟩ := pr.2.2.2.2.1
      let v := vals u (fun _ => mu)
      have hp := (Pred.raw_iff (v := v) g ht.symm hl pr.2.1).mp pr.2.2.2.2.2
      obtain ⟨δ,l,i,out⟩ := hd C g _ _ _ hp
      obtain ⟨e,he⟩ := post_complete u o pr ht.symm l out
      exact ⟨e,(matrix_iff _ _).mpr fun _ _ => he⟩
    · exact ⟨fun _ => mu,(matrix_iff _ _).mpr fun o p => (h ⟨o,p⟩).elim⟩

def dClaim : Logic.Claim := ⟨sentence⟩
theorem d_ok : dClaim.TrueIn ↔ Neutral.D := sentence_iff

end
end Neutral.Dependency

namespace Neutral.Logic
open Moore Moore.Syntax Cardinal
noncomputable section

def first (a : Claim) : Claim := leftSentence a Dependency.dClaim
def second (b : Claim) : Claim := rightSentence b Pred.uClaim

theorem pair {a b : Claim} {T : TestFamily} (ha : a.TrueIn ↔ A T)
    (alm : A T → b.TrueIn → Cardinal.continuum.{0} = 2 ^ ℵ₁)
    (p : Holds (first a).sentence) (q : Holds (second b).sentence) :
    Cardinal.continuum.{0} = ℵ_ 2 :=
  exact_literal ha Dependency.d_ok Pred.u_ok alm p q

theorem of_joint (a b : Claim) (p : Phi) (q : FixedPsi) (r : ReadsAll) :
    Holds (first a).sentence ∧ Holds (second b).sentence := by
  change (first a).TrueIn ∧ (second b).TrueIn
  simp only [first,second,leftSentence,rightSentence,Claim.conjunction_ok,
    Claim.disjunction_ok,phi_ok,psi_ok,noch_ok,Dependency.d_ok]
  exact ⟨.inr ⟨p,r.dep⟩,.inr ⟨q,p.not_CH⟩⟩

end
end Neutral.Logic
