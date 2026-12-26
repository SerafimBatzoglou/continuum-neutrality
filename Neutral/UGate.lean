import Neutral.CHDomain
/-! The literal U matrix with two universal input tables and five
output graphs. Reuse the guarded compiler for D. -/
namespace Neutral.UBool
open Moore Moore.PsiBool DBool
open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at)
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (env)
noncomputable section
variable {P : Type} [Preorder P] [Nonempty P] {θ : Cardinal.{0}} {p : P}
open Neutral.Pred (vars)

def output : Bounded.Test := .and Moore.Arithmetic.check (.and Pred.total Pred.rawTest)
def mask (i : ℕ) := decide (i < 2)
theorem typedGuard : DBool.typed mask Bounded.guard := by rfl
theorem typedOut : DBool.typed mask output := by rfl

abbrev In (P : Type) [Preorder P] [Nonempty P] := Option (Fin 2) → Obj P
abbrev Out (P : Type) [Preorder P] [Nonempty P] := Fin 5 → Obj P
def slot : Fin 5 → ℕ | 0 => 17 | 1 => 18 | 2 => 20 | 3 => 21 | _ => 22

def inputs (u : In P) : Data P := fun r => trace ((env u (fun _ => ground P ω₁)) (vars r))
def norm (u : In P) : In P | none => ground P ω | some i => u (some i)
def put (Y : Data P) : Out P := fun i => write (Order.succ ω₁) 2 (Y (slot i))
def join (X Y : Data P) : Data P := fun r => match vars r with
  | .inr (.inr _) => Y r
  | _ => X r

theorem sync (u : In P) (Y : Data P) :
    DBool.Sync (Order.succ ω₁) mask (values 0 0 ω₁) (join (inputs u) Y)
      (env (norm u) (put Y) ∘ vars) := by
  refine ⟨?_,?_,?_⟩
  · intro i m
    simp only [mask,decide_eq_true_eq] at m
    interval_cases i <;> rfl
  · intro i m
    simp only [mask,decide_eq_true_eq] at m
    interval_cases i
    · exact Order.lt_succ _
    exact (show ω < (ω₁ : O) from omega0_lt_omega_one).trans (Order.lt_succ _)
  intro r h x xs len low
  have H (j : ℕ) (e : r = j) :
      trace (write (Order.succ ω₁) (DBool.arity j) (Y j)) (x :: xs) = Y j (x :: xs) :=
    trace_write _ (e ▸ len) low
  obtain ⟨l,k,_,_,_⟩ := h
  interval_cases r <;> first | rfl | exact H _ rfl

theorem admitted_put (o : CHDom.Frame P θ) (Y : Data P) (p : P) :
    ∀ i, (inside (put Y i)).atCond p := by
  let κ := max (ℵ₁ : Cardinal.{0}) (Order.succ (ω₁ : O)).card
  have inf : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans (le_max_left ..)
  have lt : κ < θ := max_lt o.second.larger (lt_ord.mp
    ((isSuccLimit_ord (aleph0_lt_aleph_one.trans o.second.larger).le).succ_lt
      (by rw [← ord_aleph]; exact ord_lt_ord.mpr o.second.larger)))
  exact fun _ => inside_of_packed o.second inf lt (write_packed inf (le_max_right ..) _ _) p

def Supply (P : Type) [Preorder P] [Nonempty P] :=
  ∀ (X : Data P) (p : P), (admissible (X 5)).atCond p →
    ∃ q ≤ p, ∃ Y : Data P, (eval (join X Y) (values 0 0 ω₁) output).atCond q

theorem guard_eq (u : In P) (Y : Data P) :
    truth (Bounded.guard.compile vars) (env (norm u) (put Y)) = admissible (inputs u 5) := by
  rw [DBool.compile typedGuard (sync u Y),PsiBool.guard_eq]
  rfl

theorem positive (o : CHDom.Frame P θ) (s : Supply P) :
    Boolean.Positive (P := P) inside Pred.uClaim := by
  intro u p h
  change In P at u
  have eq (Y : Data P) {q : P} (l : q ≤ p)
      (a : (truth (Matrix.omega (vars 1)) (env u (put Y))).atCond q) :
      ∀ i, (env u (put Y) i =ᴮ env (norm u) (put Y) i).atCond q := by
    rintro (_|((_ | i)|i))
    · exact eq_refl _ _
    · exact CHDom.omega_eq o _ _ (Value.down _ l (h none)) a
    · exact eq_refl _ _
    · exact eq_refl _ _
  by_cases ok : ∃ r ≤ p, (truth (Matrix.omega (vars 1)) (env u (put ⊥))).atCond r ∧
      (truth (Bounded.guard.compile vars) (env u (put ⊥))).atCond r
  · obtain ⟨r,k,a,b⟩ := ok
    have g := truth_subst _ b (eq _ k a)
    rw [guard_eq u ⊥] at g
    obtain ⟨q,l,Y,m⟩ := s _ _ g
    refine ⟨q,l.trans k,put Y,admitted_put o Y q,?_⟩
    have t : (truth (output.compile vars) (env (norm u) (put Y))).atCond q := by
      rw [DBool.compile typedOut (sync u Y)]
      exact m
    have re (i) : (env (norm u) (put Y) i =ᴮ env u (put Y) i).atCond q := by
      rcases i with _|((_ | i)|i)
      · exact eq_refl _ _
      · exact eq_flip (Value.down _ l (eq ⊥ k a (vars 1)))
      · exact eq_refl _ _
      · exact eq_refl _ _
    have v := truth_subst _ t re
    change (truth ((Matrix.omega (vars 1)).imp ((Bounded.guard.imp output).compile vars))
      (env u (put Y))).atCond q
    rw [truth_imp,Bounded.Test.compile,truth_imp]
    exact (imp_at ..).mpr fun _ d _ => (imp_at ..).mpr fun _ f _ => Value.down _ (f.trans d) v
  refine ⟨p,le_rfl,put ⊥,admitted_put o ⊥ p,?_⟩
  change (truth ((Matrix.omega (vars 1)).imp ((Bounded.guard.imp output).compile vars))
    (env u (put ⊥))).atCond p
  rw [truth_imp,Bounded.Test.compile,truth_imp]
  exact (imp_at ..).mpr fun _ l a => (imp_at ..).mpr fun r k b =>
    (ok ⟨r,k.trans l,Value.down _ k a,b⟩).elim

theorem closed (o : CHDom.Frame P θ) (s : Supply P) :
    Boolean.Forces P Pred.uClaim := (CHDom.force_iff o).mpr (positive o s)

end
end Neutral.UBool
