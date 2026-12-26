import PaperII.CHSecondSparse

/-! # Bounded compiler for the arities of the B test

The graph slots differ from D at slot 24. Use the same ordinal
and tuple semantics for all argument positions.
-/
namespace PaperII.CHSecond.Filter
open Neutral
open Moore Moore.PsiBool
noncomputable section

open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at inf_at)
open Continuum.Language (Matrix)
open Moore.Bounded (Test)
open Moore.Iteration (SecondUncountable)


variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
variable {c : O} {n : ℕ} {θ κ : Cardinal.{0}}


def slot (r : ℕ) := 5 ≤ r ∧ r < 25
instance (r) : Decidable (slot r) := by unfold slot; infer_instance

def typedB (d : ℕ → Bool) : Test → Bool
  | .ordinal i => d i
  | .eq i j | .lt i j => d i && d j
  | .has r i js => Decidable.decide (slot r ∧ js.length = DBool.arity r) && (i :: js).all d
  | .neg t => typedB d t
  | .and t u | .or t u | .imp t u | .iff t u => typedB d t && typedB d u
  | .all a i t | .ex a i t => d a && Decidable.decide (40 ≤ i) && typedB (Function.update d i true) t

/-- A representation invariant for the current stack of bound variables. -/
structure Sync (c : O) (d : ℕ → Bool) (v : Vals) (g : Data P) (w : ℕ → Obj P) : Prop where
  ord : ∀ i, d i → w i = ground P (v i)
  bound : ∀ i, d i → v i < c
  grid : ∀ r, slot r → ∀ x xs, xs.length = DBool.arity r →
    (∀ a ∈ x :: xs, a < c) → trace (w r) (x :: xs) = g r (x :: xs)

theorem Sync.push {d : ℕ → Bool} {v : Vals} {g : Data P}
    {s : ℕ → α} {e : α → Obj P} (h : Sync c d v g (e ∘ s))
    {a i : ℕ} (ha : d a) (hi : 40 ≤ i) (x : (v a).ToType) :
    Sync c (Function.update d i true) (Function.update v i (grd _ x)) g
      (Continuum.Language.Matrix.add e (below P (v a) x) ∘ Function.update (some ∘ s) i none) where
  ord j hj := by
    by_cases eq : j = i
    · subst j
      simp [grd,below]
    · simp [eq] at hj
      simpa [eq] using h.ord j hj
  bound j hj := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self]
      exact x.toOrd.property.trans (h.bound a ha)
    · simp [eq] at hj
      simpa [eq] using h.bound j hj
  grid r m x xs l k := by
    have ne : r ≠ i := by unfold slot at m; omega
    simpa [ne] using h.grid r m x xs l k

theorem compile {d : ℕ → Bool} {v : Vals} {g : Data P} {s : ℕ → α} {e : α → Obj P}
    {t : Test} (ty : typedB d t) (h : Sync c d v g (e ∘ s)) :
    truth (t.compile s) e = eval g v t := by
  have ord (i) (m : d i) : e (s i) = ground P (v i) := h.ord i m
  induction t generalizing α d v with
  | ordinal i =>
    rw [Test.compile,truth_ordinal,ord i ty,eval]
    exact top_unique fun p _ => (ordinal_iff ..).mpr (ground_ord _ _)
  | eq i j =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ord i ty.1,ord j ty.2,ground_eq_val,eval]
  | lt i j =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ord i ty.1,ord j ty.2,ground_lt_val,eval]
  | has r i js =>
    simp only [typedB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ty
    obtain ⟨⟨m,z⟩,a⟩ := ty
    have b : ∀ x ∈ v i :: js.map v, x < c := by
      intro x hx
      change x ∈ List.map v (i :: js) at hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h.bound _ (a _ hj)
    have eq : js.map (e ∘ s) = (js.map v).map (ground P) := by
      rw [List.map_map]
      exact List.map_congr_left (fun j hj => ord j (a j (List.mem_cons_of_mem _ hj)))
    rw [Test.compile,member_ok,List.map_map,eq,ord i (a i (by simp)),eval]
    exact h.grid r m _ _ (by simpa) b
  | neg t ih =>
    rw [Test.compile,truth,ih ty h ord,eval]
  | and t u ih jh =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ih ty.1 h ord,jh ty.2 h ord,eval]
  | or t u ih jh =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth_or,ih ty.1 h ord,jh ty.2 h ord,eval]
  | imp t u ih jh =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth_imp,ih ty.1 h ord,jh ty.2 h ord,eval]
  | iff t u ih jh =>
    rw [typedB,Bool.and_eq_true] at ty
    rw [Test.compile,truth,truth_imp,truth_imp,ih ty.1 h ord,jh ty.2 h ord,eval,agree]
  | all a i t ih =>
    simp only [typedB,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [Test.compile,truth_all_family e _ _ _ ((ord a ha).trans (ground_eq ..)),eval]
    exact iInf_congr fun x => ih t' (h.push ha hi x) (h.push ha hi x).ord
  | ex a i t ih =>
    simp only [typedB,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [Test.compile,truth_ex _ _ e _ ((ord a ha).trans (ground_eq ..)),eval]
    exact iSup_congr fun x => ih t' (h.push ha hi x) (h.push ha hi x).ord



def mask (r : ℕ) := Decidable.decide (r < 5)

set_option maxHeartbeats 1800000 in
theorem typedReply : typedB mask BCode.reply := by rfl

set_option maxHeartbeats 1800000 in
theorem typedGuard : typedB mask BCode.guardB := by rfl

end
end PaperII.CHSecond.Filter
