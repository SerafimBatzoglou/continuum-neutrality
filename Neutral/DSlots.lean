import Neutral.DCompiler
import Neutral.Connect

/-! The slots of D in the Boolean universe. We keep the five numeral
parameters arbitrary until the guard fixes them. -/
namespace Neutral.DBool
open Moore Moore.PsiBool
open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at inf_at)
open Continuum.Language (Matrix)
open Moore.Iteration (SecondUncountable Outcome)
open Moore.PhiTree.Boolean (env)
noncomputable section
variable {P : Type} [Preorder P] [Nonempty P] {θ τ : Cardinal.{0}} {p : P}

abbrev In (P : Type) [Preorder P] [Nonempty P] := Option (Fin 13) → Obj P
abbrev Out (P : Type) [Preorder P] [Nonempty P] := Fin 17 → Obj P
abbrev Tags := Fin 5 → ℕ

def replace (u : In P) (t : Tags) : In P
  | none => ground P ω
  | some j => if h : j.val < 8 then u (some j) else ground P (t ⟨j.val - 8,by omega⟩)

def nums (t : Tags) (a b c δ : O) : Vals
  | 24 => δ
  | 30 => t 0
  | 31 => t 1
  | 32 => t 2
  | 33 => t 3
  | 34 => t 4
  | i => values a b c i

def fromInput (u : In P) (r : ℕ) : Grid P :=
  match Dependency.vars r with
  | .inr (.inl i) => trace (u i)
  | _ => ⊥

def fill (X Y : Data P) (r : ℕ) : Grid P :=
  match Dependency.vars r with
  | .inr (.inl _) => X r
  | _ => Y r

def outSlot : Fin 17 → ℕ
  | 0 => 2 | 1 => 3 | 2 => 4
  | 12 => 23 | 13 => 24 | 14 => 25 | 15 => 26 | 16 => 27
  | i => 5 + i.val

def outputs (a b c δ : O) (Y : Data P) (i : Fin 17) : Obj P :=
  if domain (outSlot i) then ground P (nums (fun _ => 0) a b c δ (outSlot i))
  else write (Order.succ c) (arity (outSlot i)) (Y (outSlot i))

structure Bounds (θ : Cardinal.{0}) (a b c δ : O) : Prop where
  high : ω₁ ≤ c
  left : a ≤ c
  right : b ≤ c
  short : c < θ.ord
  small : δ < ω₁

variable {a b c δ : O}

theorem position (m : Bounds θ a b c δ) (t : Tags) (i : ℕ) (h : domain i) :
    nums t a b c δ i < Order.succ c := by
  apply Order.lt_succ_iff.mpr
  simp only [domain,decide_eq_true_eq] at h
  have sm (n : ℕ) := ((natCast_lt_omega0 n).trans Syntax.small_omega).le.trans m.high
  rcases h with h|rfl|h
  · interval_cases i
    · exact m.high
    · exact Syntax.small_omega.le.trans m.high
    · exact le_rfl
    · exact m.left
    exact m.right
  · exact m.small.le.trans m.high
  obtain ⟨l,u⟩ := h
  interval_cases i
  · exact sm (t 0)
  · exact sm (t 1)
  · exact sm (t 2)
  · exact sm (t 3)
  exact sm (t 4)

theorem small (s : SecondUncountable P θ) (m : Bounds θ a b c δ)
    (Y : Data P) (p : P) : (admitted (outputs a b c δ Y)).atCond p := by
  let κ := max (ℵ₁ : Cardinal.{0}) (Order.succ c).card
  have inf : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans (le_max_left ..)
  have lt : κ < θ := max_lt s.larger (lt_ord.mp
    ((isSuccLimit_ord (aleph0_lt_aleph_one.trans s.larger).le).succ_lt m.short))
  apply (all_at ..).mpr
  intro i
  apply inside_of_packed s inf lt
  unfold outputs
  split
  · next h =>
      exact Packed.ground_packed inf _
        ((Ordinal.card_le_card (position m _ _ h).le).trans (le_max_right ..))
  · exact write_packed inf (le_max_right ..) _ _

theorem sync (m : Bounds θ a b c δ) (u : In P) (t : Tags) (Y : Data P) :
    Sync (Order.succ c) domain (nums t a b c δ) (fill (fromInput u) Y)
      (env (replace u t) (outputs a b c δ Y) ∘ Dependency.vars) := by
  refine ⟨?_,position m t,?_⟩
  · intro i h
    simp only [domain,decide_eq_true_eq] at h
    rcases h with h|rfl|⟨l,h⟩
    · interval_cases i <;> rfl
    · rfl
    interval_cases i <;> rfl
  intro i h x xs len low
  have H (j : ℕ) (e : i = j) :
      trace (write (Order.succ c) (arity j) (Y j)) (x :: xs) = Y j (x :: xs) :=
    trace_write _ (e ▸ len) low
  obtain ⟨l,k,m₁,m₂,m₃⟩ := h
  interval_cases i <;> first | contradiction | rfl | exact H _ rfl

omit [Nonempty P] in
set_option maxHeartbeats 2500000 in
theorem pre_fixed (X Y : Data P) (t : Tags) (a b c δ : O) :
    eval (fill X Y) (nums t a b c δ) Dependency.pre =
      eval X (nums t 0 0 ω₁ 0) Dependency.pre := by rfl

end
end Neutral.DBool
