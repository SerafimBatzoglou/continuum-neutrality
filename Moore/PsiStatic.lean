import Moore.PsiGraph

/-!
# Ground arithmetic and the canonical six-coordinate rank graph

Absolute relations on countable ordinals can be checked once in H
and lifted to full Boolean truth. The proof concerns only tests which
use these relations and ground ordinal bounds.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Continuum.FiniteHeight
open Continuum (Value)
open Continuum.Value (all_at some_at)
open Moore.Bounded (Test)
open Moore.Syntax (H mu)
open scoped Classical

variable {P : Type} [Preorder P]

theorem cneg (u : Prop) : (Value.const P u)ᶜ = Value.const P (¬ u) :=
  Value.ext fun p => ⟨fun h => h p le_rfl,fun h _ _ => h⟩

theorem cand (u z : Prop) :
    Value.const P u ⊓ Value.const P z = Value.const P (u ∧ z) := Value.ext fun _ => Iff.rfl

theorem cor (u z : Prop) :
    Value.const P u ⊔ Value.const P z = Value.const P (u ∨ z) :=
  Value.ext fun p => ⟨fun h => (h p le_rfl).choose_spec.2,fun h q _ => ⟨q,le_rfl,h⟩⟩

theorem cimp (u z : Prop) :
    (Value.const P u)ᶜ ⊔ Value.const P z = Value.const P (u → z) := by
  rw [cneg,cor,← imp_iff_not_or]

theorem ciff (u z : Prop) :
    agree (Value.const P u) (Value.const P z) = Value.const P (u ↔ z) := by
  rw [agree,cimp,cimp,cand,← iff_iff_implies_and_implies]

theorem call {X : Type} (f : X → Prop) :
    (⨅ i, Value.const P (f i)) = Value.const P (∀ i, f i) :=
  Value.ext fun p => all_at _ p

theorem cex {X : Type} (f : X → Prop) :
    (⨆ i, Value.const P (f i)) = Value.const P (∃ i, f i) := by
  apply Value.ext
  intro p
  rw [some_at]
  exact ⟨fun h => (h p le_rfl).choose_spec.2,fun h q _ => ⟨q,le_rfl,h⟩⟩

def obj (a : O) : H := if h : a < ω_ 2 then Test.atOrd h else mu

theorem obj_ord {a : O} (h : a < ω_ 2) : obj a = Test.atOrd h := dite_eq_left h

theorem obj_point (a : O) (h : a < ω_ 2) (x : a.ToType) :
    obj (grd a x) = Test.pt h x := obj_ord (x.toOrd.property.trans h)

def liftGrid (P : Type) [Preorder P] (z : H) : Grid P
  | [] => ⊥
  | a :: xs => Value.const P (Bounded.Has z (obj a) (xs.map obj))

def aux (i : ℕ) : Bool := decide (i = 17 ∨ i = 18 ∨ i = 31)

def fixed : Test → Bool
  | .ordinal _ | .eq _ _ | .lt _ _ => true
  | .has r _ _ => aux r
  | .neg t => fixed t
  | .and t u | .or t u | .imp t u | .iff t u => fixed t && fixed u
  | .all _ _ t | .ex _ _ t => fixed t

structure Absolute (d : ℕ → Bool) (v : Vals) (g : Data P) (e : ℕ → H) : Prop where
  ord : ∀ i, d i → e i = obj (v i)
  bound : ∀ i, d i → v i < ω_ 2
  grid : ∀ i, aux i → g i = liftGrid P (e i)

variable {d : ℕ → Bool} {v : Vals} {g : Data P} {e : ℕ → H}

theorem Absolute.push (h : Absolute d v g e)
    {a i : ℕ} (ha : d a) (hi : 50 ≤ i) (x : (v a).ToType) :
    Absolute (Function.update d i true) (Function.update v i (grd _ x)) g
      (Function.update e i (Test.pt (h.bound a ha) x)) where
  ord j hj := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self,Function.update_self,obj_point _ (h.bound a ha)]
    · simp [eq] at hj
      simpa [eq] using h.ord j hj
  bound j hj := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self]
      exact x.toOrd.property.trans (h.bound a ha)
    · simp [eq] at hj
      simpa [eq] using h.bound j hj
  grid j a := by
    have ne : j ≠ i := by simp only [aux,decide_eq_true_eq] at a; omega
    simpa [ne] using h.grid j a

theorem absolute {t : Test} (ty : typed d t) (fx : fixed t) (h : Absolute d v g e) :
    eval g v t = Value.const P (t.eval e) := by
  induction t generalizing d v e with
  | ordinal i =>
    rw [eval,Test.eval,h.ord i ty,obj_ord (h.bound i ty)]
    exact le_antisymm (fun _ _ => ord_valid) le_top
  | eq i j =>
    rw [typed,Bool.and_eq_true] at ty
    rw [eval,Test.eval,h.ord i ty.1,h.ord j ty.2,obj_ord (h.bound i ty.1),
      obj_ord (h.bound j ty.2)]
    apply congrArg (Value.const P)
    apply propext
    exact ⟨fun eq => by simp [Test.atOrd,eq],fun eq =>
      Ordinal.toZFSet_injective (congrArg Subtype.val eq)⟩
  | lt i j =>
    rw [typed,Bool.and_eq_true] at ty
    rw [eval,Test.eval,h.ord i ty.1,h.ord j ty.2,obj_ord (h.bound i ty.1),
      obj_ord (h.bound j ty.2),Test.atOrd,Test.atOrd,mem_ord]
  | has r i js =>
    simp only [typed,Bool.and_eq_true,List.all_eq_true] at ty
    have eq : js.map e = (js.map v).map obj := by
      rw [List.map_map]
      exact List.map_congr_left (fun j hj => h.ord j (ty.2 _ (List.mem_cons_of_mem _ hj)))
    rw [eval,h.grid r fx,liftGrid,Test.eval,h.ord i (ty.2 _ (by simp)),eq]
  | neg t ih => rw [eval,ih ty fx h,cneg,Test.eval]
  | and t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [fixed,Bool.and_eq_true] at fx
    rw [eval,ih ty.1 fx.1 h,jh ty.2 fx.2 h,cand,Test.eval]
  | or t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [fixed,Bool.and_eq_true] at fx
    rw [eval,ih ty.1 fx.1 h,jh ty.2 fx.2 h,cor,Test.eval]
  | imp t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [fixed,Bool.and_eq_true] at fx
    rw [eval,ih ty.1 fx.1 h,jh ty.2 fx.2 h,cimp,Test.eval]
  | iff t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [fixed,Bool.and_eq_true] at fx
    rw [eval,ih ty.1 fx.1 h,jh ty.2 fx.2 h,ciff,Test.eval]
  | all a i t ih =>
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [eval,Test.eval,h.ord _ ha,obj_ord (h.bound a ha),Test.ax,← call]
    exact iInf_congr fun x => ih t' fx (h.push ha hi x)
  | ex a i t ih =>
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [eval,Test.eval,h.ord _ ha,obj_ord (h.bound a ha),Test.exx,← cex]
    exact iSup_congr fun x => ih t' fx (h.push ha hi x)

def static (i : ℕ) : H :=
  if i = 17 then Reading.Check.Arithmetic.laws_exist.choose
  else if i = 18 then Reading.Check.Arithmetic.laws_exist.choose_spec.choose
  else if i = 31 then Ranks.exists_graph.choose
  else if i = 1 then zeroHeight 1
  else mu

def basic (i : ℕ) := decide (i < 2)

theorem static_ok (h : ∀ i, aux i → g i = liftGrid P (static i))
    (m : v 0 = ω₁) (o : v 1 = ω) : Absolute basic v g static := by
  have lt : (ω₁ : O) < ω_ 2 := omega_lt_omega.mpr one_lt_two
  refine ⟨?_,?_,h⟩
  · intro i k
    simp only [basic,decide_eq_true_eq] at k
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · rw [m,obj_ord lt]; rfl
    · rw [o,obj_ord (Syntax.small_omega.trans lt)]
      exact Syntax.omega_val.symm.trans (by simp [Syntax.val,Syntax.firstLimit,
        Test.atOrd,ToType.toOrd])
  · intro i k
    simp only [basic,decide_eq_true_eq] at k
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · rwa [m]
    · rw [o]; exact Syntax.small_omega.trans lt

theorem static_top (h : ∀ i, aux i → g i = liftGrid P (static i))
    (m : v 0 = ω₁) (o : v 1 = ω) :
    eval g v Moore.Arithmetic.check = ⊤ ∧ eval g v Bounded.Rank.check = ⊤ := by
  have a := static_ok h m o
  have ht : Moore.Arithmetic.check.eval static :=
    (Moore.Arithmetic.check_eval rfl).mpr Reading.Check.Arithmetic.laws_exist.choose_spec.choose_spec
  have hr : Bounded.Rank.check.eval static :=
    (Bounded.Rank.check_ok _ rfl).mpr Ranks.exists_graph.choose_spec
  rw [absolute (t := Moore.Arithmetic.check) (by rfl) (by rfl) a,
    absolute (t := Bounded.Rank.check) (by rfl) (by rfl) a]
  exact ⟨top_unique fun _ _ => ht,top_unique fun _ _ => hr⟩

end
end Moore.PsiBool
