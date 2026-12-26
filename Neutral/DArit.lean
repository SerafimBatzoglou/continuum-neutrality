import Neutral.LineDirect
/-! Arithmetic is a guarded input. Its Boolean graphs need only be
correct below the condition on which the premise holds. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Ordinal
open Moore.Reading.Check.Arithmetic
open Continuum (Value)
open Continuum.Value (imp_at)
noncomputable section
variable {P : Type} [Preorder P] {p : P} {X : Data P} {t : Tags}
  {x y : Value P} {A : Prop}

theorem transfer (e : (agree x y).atCond p) (h : Local p y A) : Local p x A :=
  fun q l => ((Iff.intro ((imp_at ..).mp e.1 q l) ((imp_at ..).mp e.2 q l))).trans (h q l)

structure Calc (p : P) (X : Data P) : Prop where
  add : ∀ i j k : ℕ, Local p (X 17 [i,j,k]) (i+j=k)
  mul : ∀ i j k : ℕ, Local p (X 18 [i,j,k]) (i*j=k)

def check (X : Data P) : Value P :=
  (allO ω fun i => allO ω fun j => allO ω fun k =>
    implies (natZero j) (agree (X 17 [i,j,k]) (same i k))) ⊓
  ((allO ω fun i => allO ω fun j => allO ω fun u => allO ω fun k =>
    implies (natNext j u) (agree (X 17 [i,u,k]) (exO ω fun v => X 17 [i,j,v] ⊓ natNext v k))) ⊓
  ((allO ω fun i => allO ω fun j => allO ω fun k =>
    implies (natZero j) (agree (X 18 [i,j,k]) (natZero k))) ⊓
  (allO ω fun i => allO ω fun j => allO ω fun u => allO ω fun k =>
    implies (natNext j u) (agree (X 18 [i,u,k]) (exO ω fun v => X 18 [i,j,v] ⊓ X 17 [v,i,k])))))

theorem calculate (h : (check X).atCond p) : Calc p X := by
  obtain ⟨a,b,c,d⟩ := h
  have add (i j k : ℕ) : Local p (X 17 [i,j,k]) (i+j=k) := by
    induction j generalizing k with
    | zero =>
      exact transfer ((imp_at ..).mp (all_num.mp (all_num.mp (all_num.mp a i) 0) k) _ le_rfl
        ((zero_local _ 0).of (zero_iff.mpr rfl))) (Local.eqN _ _ _)
    | succ j ih =>
      apply transfer ((imp_at ..).mp
        (all_num.mp (all_num.mp (all_num.mp (all_num.mp b i) j) (j+1)) k) _ le_rfl
        ((next_local _ j (j+1)).of (next_iff.mpr rfl)))
      apply (Local.exN fun v => (ih v).and (next_local p v k)).cast
      simp only [next_iff,exists_eq_left',Nat.add_succ]
  refine ⟨add,?_⟩
  intro i j k
  induction j generalizing k with
  | zero =>
    apply transfer ((imp_at ..).mp (all_num.mp (all_num.mp (all_num.mp c i) 0) k) _ le_rfl
      ((zero_local _ 0).of (zero_iff.mpr rfl)))
    exact (zero_local p k).cast (by simp [zero_iff,eq_comm])
  | succ j ih =>
    apply transfer ((imp_at ..).mp
      (all_num.mp (all_num.mp (all_num.mp (all_num.mp d i) j) (j+1)) k) _ le_rfl
      ((next_local _ j (j+1)).of (next_iff.mpr rfl)))
    apply (Local.exN fun v => (ih v).and (add v i k)).cast
    simp [Nat.mul_succ]

theorem Calc.paired (h : Calc p X) (i j k : ℕ) : Local p (pairing X i j k) (Nat.pair i j = k) := by
  have laws : Laws (fun i j k => i+j=k) (fun i j k => i*j=k) := laws_iff.mpr (by simp)
  apply Local.cast _ (pairing_iff laws i j k)
  refine Local.or ((Local.ltN p i j).and (Local.exN ?_))
    ((Local.ltN p i j).neg.and (Local.exN ?_))
  · exact fun v => (h.mul _ _ _).and (h.add _ _ _)
  exact fun v => Local.exN fun w => (h.mul _ _ _).and ((h.add _ _ _).and (h.add _ _ _))

def Pairs (p : P) (X : Data P) :=
  ∀ i j k : ℕ, Local p (X 28 [i,j,k]) (Nat.pair i j = k)

def pairTest (X : Data P) :=
  allO ω fun i => allO ω fun j => allO ω fun k => agree (X 28 [i,j,k]) (pairing X i j k)

theorem Calc.pairs (a : Calc p X) (b : (pairTest X).atCond p) : Pairs p X :=
  fun i j k => transfer (all_num.mp (all_num.mp (all_num.mp b i) j) k) (a.paired i j k)

def fixed : Tags := fun i => i.val

theorem tags (e : (eval X (nums t 0 0 ω₁ 0) EvalSyntax.tagTest).atCond p) : t = fixed := by
  obtain ⟨_,_,_,_,_,a,b,c,d,f⟩ := e
  have z := zero_iff.mp ((zero_local p (t 0)).get a)
  have l := next_iff.mp ((next_local p (t 0) (t 1)).get b)
  have m := next_iff.mp ((next_local p (t 1) (t 2)).get c)
  have n := next_iff.mp ((next_local p (t 2) (t 3)).get d)
  have o := next_iff.mp ((next_local p (t 3) (t 4)).get f)
  funext i
  fin_cases i <;> simp [fixed,← o,← n,← m,← l,z]


def cell (X : Data P) (k : ℕ) (i n : O) := X k [i,n,i]

def lengths (X : Data P) := allO ω₁ fun i => exO ω fun n =>
  allO ω fun m => agree (cell X 20 i m) (same m n)

def entry (X : Data P) (d n i : O) :=
  allO ω₁ fun j => agree (X 5 [d,n,j]) (less i j)

def along (X : Data P) (d m : O) (U : O → O → Value P) :=
  allO ω fun n => implies (less n m)ᶜ
    (allO ω₁ fun i => implies (entry X d n i)
      (allO ω fun l => implies (cell X 20 i l) (U i l)))

def good (X : Data P) (d : O) :=
  ((exO ω fun m => along X d m (fun i l => allO ω fun k =>
      implies (less k l) (agree (cell X 21 i k) (cell X 22 d k)))) ⊓
   (allO ω fun k => exO ω fun m => along X d m (fun _ l => less k l))) ⊓
  (exO ω fun j => allO ω fun k => allO ω fun n =>
    implies (pairing X j k n) (agree (cell X 6 d k) (cell X 22 d n)))

structure Legal (p : P) (X : Data P) : Prop where
  arith : Calc p X
  pairs : Pairs p X
  cut : (admissible (tab (fun d n i => X 5 [d,n,i]))).atCond p
  total : (lengths X).atCond p
  raw : ∀ d : Moore.Reading.I, AtLimit d → (good X (lv d)).atCond p

theorem legal (e : (eval X (nums t 0 0 ω₁ 0) Dependency.pre).atCond p) :
    t = fixed ∧ Legal p X := by
  obtain ⟨a,b,c,d,f,g⟩ := e
  have ar := calculate (X := X) (p := p) b
  refine ⟨tags (t := t) (X := X) (p := p) d,ar,ar.pairs c,a,f,?_⟩
  intro i m
  have r : (allO ω₁ fun i => implies (lim i) (good X i)).atCond p := g
  exact (imp_at ..).mp (all_lv.mp r i) p le_rfl (limit_at (lv_lt i) m p)

theorem Legal.schedule (a : Legal p X) :
    ∃ T : Iteration.Table P, Iteration.Ladder T ∧ CutsAt p X T := by
  obtain ⟨T,h,e⟩ := schedule_ladder (fun d n i => X 5 [d,n,i])
  exact ⟨T,h,comparisons_stable a.cut (e _ a.cut)⟩

end
end Neutral.DBool
