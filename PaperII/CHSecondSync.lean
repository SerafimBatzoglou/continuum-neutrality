import PaperII.CHSecondProject
import Neutral.Widths

/-! # Normalizing literal inputs and constructing the reply environment -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (env)
open scoped Flypitch bSet
variable {Q : Type} [Preorder Q] {θ : Cardinal.{0}} {A : Address} {r : Q}

variable [Nonempty P]

abbrev Tuple (θ : Cardinal.{0}) (P : Type) := Option BCode.U → SmallName θ P
abbrev Out (P : Type) [Preorder P] [Nonempty P] := BCode.E → Obj P

def raw (u : Tuple θ P) := env (SmallName.interpretation ∘ u) (fun _ : BCode.E => ground P ω₁)
def inputs (u : Tuple θ P) : Data P := fun r => trace (raw u (BCode.slot r))

def norm (u : Tuple θ P) (A : Address) : Option BCode.U → Obj P
  | none => ground P ω
  | some i => match i.val with
    | 2 => ground P A.c
    | 3 => ground P A.a
    | 4 => ground P A.b
    | _ => (u (some i)).interpretation

def put (A : Address) (Y : Data P) : Out P := fun i => write (Order.succ A.c) 2 (Y (i.val + 17))

def initial (u : Tuple θ P) (A : Address) := env (norm u A) (fun _ : BCode.E => ground P ω₁)
def final (u : Tuple θ P) (A : Address) (Y : Data P) := env (norm u A) (put A Y)

theorem sync (u : Tuple θ P) (A : Address) (Y : Out P) (X : Data P)
    (e : ∀ r, slot r → ∀ x xs, xs.length = DBool.arity r →
    (∀ a ∈ x :: xs, a < Order.succ A.c) →
      trace (env (norm u A) Y (BCode.slot r)) (x :: xs) = X r (x :: xs)) :
    Sync (Order.succ A.c) mask (values A.a A.b A.c) X (env (norm u A) Y ∘ BCode.slot) := by
  have s (i) (h : mask i) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    simp only [mask,decide_eq_true_eq] at h
    omega
  refine ⟨?_,?_,e⟩
  · intro i h
    rcases s i h with rfl|rfl|rfl|rfl|rfl <;> rfl
  intro i h
  have ac := A.ab.trans A.bc
  have mc := A.mu.trans ac
  apply Order.lt_succ_iff.mpr
  rcases s i h with rfl|rfl|rfl|rfl|rfl
  · exact mc.le
  · exact (Syntax.small_omega.trans mc).le
  · exact le_rfl
  · exact ac.le
  · exact A.bc.le

theorem pre_sync (u : Tuple θ P) (A : Address) :
    Sync (Order.succ A.c) mask (values A.a A.b A.c) (inputs u) (initial u A ∘ BCode.slot) := by
  apply sync
  rintro r ⟨l,m⟩ x xs _ _
  interval_cases r <;> rfl

variable [Nonempty Q] {t : P} (top : ∀ q, q ≤ t) (π : CH.Cut P Q)

include top in
theorem post_sync (u : Tuple θ P) (A : Address) (sm : A.c < θ.ord) (Y : Data Q) :
    Sync (Order.succ A.c) mask (values A.a A.b A.c) (join (reindex π.map (inputs u)) Y)
      (final (SmallName.map π.send ∘ u) A Y ∘ BCode.slot) := by
  apply sync
  rintro r ⟨l,m⟩ x xs e h
  by_cases k : r < 17
  · have b : ∀ a ∈ x :: xs, a < θ.ord := fun a d => (Order.lt_succ_iff.mp (h _ d)).trans_lt sm
    interval_cases r <;> exact Pass.row top π (u (some _)) x xs b
  have len : xs.length = 2 := by interval_cases r <;> exact e
  interval_cases r <;> exact trace_write (Y _) len h

end Filter

end
end PaperII.CHSecond
