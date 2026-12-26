import PaperII.CHFirstMarks
/-! # All bounded tests on the witness environment -/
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
open Moore.Bounded (Test)
open Continuum.Language (Matrix)

def watched : Test → Bool
  | .has r _ _ => decide (r = 5 ∨ (8 ≤ r ∧ r ≤ 16))
  | .neg t | .all _ _ t | .ex _ _ t => watched t
  | .and t u | .or t u | .imp t u | .iff t u => watched t && watched u
  | _ => true

omit [Nonempty P] in
theorem watches {g h : Data P} (f : ∀ i, i = 5 ∨ 8 ≤ i ∧ i ≤ 16 → g i = h i)
    {t : Test} (m : watched t) (v : Vals) : eval g v t = eval h v t := by
  induction t generalizing v with
  | has r i js => rw [eval,eval,f r (of_decide_eq_true m)]
  | neg t ih => rw [eval,eval,ih m]
  | all a i t ih => rw [eval,eval]; exact iInf_congr fun _ => ih m _
  | ex a i t ih => rw [eval,eval]; exact iSup_congr fun _ => ih m _
  | and t u ih jh | or t u ih jh | imp t u ih jh | iff t u ih jh =>
    rw [watched,Bool.and_eq_true] at m
    rw [eval,eval,ih m.1,jh m.2]
  | ordinal | eq | lt => rfl

namespace ReadingData
variable (R : ReadingData e) {p : Fiber e} {v : ℕ → Obj (Fiber e)}

def response (r : ACode.E) : Obj (Fiber e) :=
  if r.val < 5 then ground _ (values a b c r.val)
  else if r.val ≤ 16 then write (Order.succ c) (arity r.val) (R.g r.val)
  else if r.val = 17 then arithName _ plus
  else if r.val = 18 then arithName _ times
  else if r.val = 19 then R.pool
  else if r.val = 20 then R.rel
  else arithName _ idx

def target (u : Option ACode.U → Obj (Fiber e)) :=
  PhiTree.Boolean.env (Language.Matrix.add (fun i => u (some i)) (ground _ ω)) R.response

def slots (u : Option ACode.U → Obj (Fiber e)) := R.target u ∘ ACode.slot

def grid (v : ℕ → Obj (Fiber e)) : Data (Fiber e) :=
  fun i => if 8 ≤ i ∧ i ≤ 16 then R.g i else trace (v i)

variable {u : Option ACode.U → Obj (Fiber e)}

theorem ltC (K : Cuts a b c) : ω₁ < c := K.low.trans (K.ab.trans K.bc)

theorem sync (u : Option ACode.U → Obj (Fiber e)) :
    Sync (Order.succ c) base (values a b c) (R.grid (R.slots u)) (R.slots u) := by
  refine ⟨?_,bounded (ltC (K := K)).le (K.ab.trans K.bc).le K.bc.le,?_⟩
  · intro i h
    simp only [base,decide_eq_true_eq] at h
    have m : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases m with rfl|rfl|rfl|rfl|rfl <;> rfl
  intro i _ _ x xs len small
  unfold grid
  split
  · next h =>
    have eq : R.slots u i = write (Order.succ c) (arity i) (R.g i) := by
      have hi : i < 22 := by omega
      simp only [slots,Function.comp_apply,ACode.slot,ite_eq_right (show i ≠ 0 by omega),
        ite_eq_right (show i ≠ 1 by omega),ite_eq_right (show i ≠ 5 by omega),
        ite_eq_right (show i ≠ 7 by omega),target,PhiTree.Boolean.env,Sum.elim_inr,
        response,Nat.mod_eq_of_lt hi,ite_eq_right (show ¬i < 5 by omega),ite_eq_left h.2]
    rw [eq]
    exact trace_write _ len small
  rfl

theorem display (h : ∀ i : I, ∀ p : Fiber e,
    (ground _ (lv i) ∈ᴮ u (some 1)).atCond p ↔ (D.key i).atCond p.base) :
    R.Display (R.slots u) := by
  refine ⟨rfl,rfl,h,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro d n
  have t := (R.sync u).grid 14 (by decide) (by decide) (lv d) [n] rfl
  have sm : ∀ x ∈ [lv d,(n : O)], x < Order.succ c := by
    have l := (ltC (K := K)).trans (Order.lt_succ c)
    simp only [List.forall_mem_cons]
    exact ⟨(lv_lt d).trans l,(natCast_lt_omega0 n).trans (Syntax.small_omega.trans l),by simp⟩
  exact t sm

def shifted (v : ℕ → Obj (Fiber e)) : Data (Fiber e) :=
  fun i => if i = 5 then R.g i else R.grid v i

structure Projects (D : Input P) (e : Mix.Coding (D.task K).system E)
    (u : Option ACode.U → Obj (Fiber e)) : Prop where
  key : ∀ i : I, ∀ p : Fiber e, (ground _ (lv i) ∈ᴮ u (some 1)).atCond p ↔ (D.key i).atCond p.base
  stable : ∀ p, (admissible (fun xs => trace (u (some 0)) xs)).atCond p →
    ∀ d n x : O, d < ω₁ → n < ω → x < ω₁ →
      Stable p (trace (u (some 0)) [d,n,x]) (table e d n x)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem scan (h : Projects D e u) (m : (admissible (trace (u (some 0)))).atCond p) :
    (eval (R.grid (R.slots u)) (values a b c) ACode.ScanSyntax.valid).atCond p := by
  have z : Match p (R.grid (R.slots u)) (R.shifted (R.slots u)) :=
    ⟨h.stable p m,fun _ _ => Stable.refl _ _,fun _ l _ => (ite_eq_right l).symm⟩
  have x : ∀ r, r = 5 ∨ 8 ≤ r ∧ r ≤ 16 → R.shifted (R.slots u) r = R.g r := by
    intro i hi
    rcases hi with rfl | h
    · rfl
    simp only [shifted,grid,ite_eq_left h,ite_self]
  apply (z.eval (t := ACode.ScanSyntax.valid) (d := fun _ => 2) (by rfl)
    ⟨rfl,rfl,by simp,by simp⟩ p le_rfl).mpr
  rw [watches x (by rfl)]
  exact R.valid_at p

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem reading (h : Projects D e u) (p : Fiber e) :
    (truth ((Bounded.guard.imp ACode.reading).compile ACode.slot) (R.target u)).atCond p := by
  rw [Test.compile,truth_imp,imp_at,PsiBool.compile guard_typed (R.sync u),guard_eq]
  intro q _ m
  have W := R.display h.key
  rw [ACode.reading,Test.compile,truth,Test.compile,truth,Test.compile,truth,
    PsiBool.compile (t := Bounded.address) (by rfl) (R.sync u),
    PsiBool.compile (t := ACode.ScanSyntax.valid) (by rfl) (R.sync u),
    raw_eq,raw_eq]
  exact ⟨⟨trivial,trivial,trivial,K.low,K.ab,K.bc⟩, R.scan h m,
    checked_at _ W.omega W.plus W.times W.idx q,R.presentations_at W q⟩

end ReadingData
end
end PaperII.CHFirst
