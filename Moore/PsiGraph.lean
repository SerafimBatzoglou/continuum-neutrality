import Moore.PsiDomain
import Moore.Second

/-!
# Writing finite-arity ordinal relations and evaluating membership

The Boolean graphs below are indexed by lists of ordinals. Only a
fixed arity and entries below one ground bound are used at each slot.
The bounded formulas test the actual Kuratowski tuples.
-/
namespace Moore.PsiBool
noncomputable section

open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at inf_at)
open Continuum.Language (Matrix)
open Moore.Bounded (Test)
open Moore.Iteration (SecondUncountable)

abbrev O := Ordinal.{0}
abbrev Grid (P : Type) [Preorder P] := List O → Value P
abbrev Data (P : Type) [Preorder P] := ℕ → Grid P
abbrev Vals := ℕ → O

variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
variable {c : O} {n : ℕ} {θ κ : Cardinal.{0}}

def tuple (x : Obj P) : List (Obj P) → Obj P
  | [] => x
  | y :: ys => bSet.pair x (tuple y ys)

theorem tail_mem (x y : Obj P) (p : P) :
    ∃ u : Obj P, (u ∈ᴮ bSet.pair x y).atCond p ∧ (y ∈ᴮ u).atCond p := by
  refine ⟨({x,y} : Obj P),?_,?_⟩
  · change (({x,y} : Obj P) ∈ᴮ ({{x},{x,y}} : Obj P)).atCond p
    rw [mem_two,bSet.bv_eq_refl,sup_top_eq]
    trivial
  · rw [mem_two,bSet.bv_eq_refl,sup_top_eq]
    trivial

theorem nested_ok {α : Type} (z x : α) (xs : List α) (v : α → Obj P) :
    truth (Bounded.nested z x xs) v = v z =ᴮ tuple (v x) (xs.map v) := by
  match xs with
  | [] => rw [Bounded.nested,truth,List.map_nil,tuple]
  | y :: ys =>
    have eq (a b : Obj P) : truth (Bounded.nested none ((some ∘ some) y) (ys.map (some ∘ some)))
        (Matrix.add (Matrix.add v a) b) = b =ᴮ tuple (v y) (ys.map v) := by
      rw [nested_ok,List.map_map]
      rfl
    rw [Bounded.nested,List.map_cons,tuple,truth_exists]
    simp only [truth_exists,truth,truth_pair,Matrix.add_none,eq]
    apply Value.ext
    intro p
    constructor
    · intro h
      apply Value.regular
      intro q l
      obtain ⟨r,k,a,_,t⟩ := (some_at ..).mp h q l
      obtain ⟨s,j,b,_,g,u⟩ := (some_at ..).mp t r le_rfl
      exact ⟨s,j.trans k,eq_trans g (pair_of_eq (eq_refl _ _) u)⟩
    · intro h
      apply (some_at ..).mpr
      intro q l
      obtain ⟨a,t,m⟩ := tail_mem (v x) (tuple (v y) (ys.map v)) q
      have g := Value.down _ l h
      refine ⟨q,le_rfl,a,mem_subst (eq_refl _ _) (eq_flip g) t,(some_at ..).mpr ?_⟩
      intro r k
      exact ⟨r,le_rfl,_,Value.down _ k m,Value.down _ k g,eq_refl _ _⟩
termination_by xs.length
decreasing_by simp [*]

theorem member_ok (r x : α) (xs : List α) (v : α → Obj P) :
    truth (Bounded.member r x xs) v = tuple (v x) (xs.map v) ∈ᴮ v r := by
  rw [Bounded.member,truth_exists]
  simp only [nested_ok,Matrix.add_none,Matrix.add_some,List.map_map]
  exact exists_equal (v r) (tuple (v x) (xs.map v))

def trace (z : Obj P) : Grid P
  | [] => ⊥
  | x :: xs => tuple (ground P x) (xs.map (ground P)) ∈ᴮ z

def Args (c : O) : ℕ → Type
  | 0 => c.ToType
  | n+1 => c.ToType × Args c n

def coord (P : Type) [Preorder P] [Nonempty P] (c : O) :
    (n : ℕ) → Coordinates P (Args c n)
  | 0 => Coordinates.ord P c
  | n+1 => (Coordinates.ord P c).prod (coord P c n)

def args (c : O) : (n : ℕ) → Args c n → List O
  | 0, x => [(show c.ToType from x).toOrd.val]
  | n+1, t =>
    let z : c.ToType × Args c n := t
    z.1.toOrd.val :: args c n z.2

theorem tuple_exists {x : O} {xs : List O} (len : xs.length = n)
    (small : ∀ a ∈ x :: xs, a < c) :
    ∃ t : Args c n, args c n t = x :: xs ∧
      (coord P c n).point t = tuple (ground P x) (xs.map (ground P)) := by
  induction xs generalizing n x with
  | nil =>
    subst n
    refine ⟨ToType.mk ⟨x,small _ (by simp)⟩,?_⟩
    simp [args,coord,Coordinates.ord,tuple,ToType.toOrd]
  | cons y ys ih =>
    subst n
    obtain ⟨t,u,v⟩ := ih (x := y) rfl (fun a h => small _ (List.mem_cons_of_mem _ h))
    refine ⟨(ToType.mk ⟨x,small _ (by simp)⟩,t),?_⟩
    simp only [List.length_cons,args,ToType.toOrd,OrderIso.symm_apply_apply,
      u,coord,Coordinates.prod,Coordinates.ord,List.map_cons,tuple]
    exact ⟨trivial,congrArg _ v⟩

def write (c : O) (n : ℕ) (g : Grid P) :=
  (coord P c n).write (g ∘ args c n)

theorem trace_write (g : Grid P) {x : O} {xs : List O} (len : xs.length = n)
    (small : ∀ a ∈ x :: xs, a < c) : trace (write c n g) (x :: xs) = g (x :: xs) := by
  obtain ⟨t,u,v⟩ := tuple_exists (P := P) len small
  rw [trace,← v]
  exact (congrFun ((coord P c n).trace_write (g ∘ args c n)) t).trans (congrArg g u)

theorem write_packed (inf : ℵ₀ ≤ κ) (h : c.card ≤ κ) (n : ℕ) (g : Grid P) :
    Packed κ (write c n g) := by
  have size : #(Args c n) ≤ κ := by
    induction n with
    | zero => exact (mk_toType c).le.trans h
    | succ n ih =>
      exact Continuum.Iteration.ListName.prod inf ((mk_toType c).le.trans h) ih
  apply Coordinates.packed_write inf _ size
  have pt (i : c.ToType) : Packed κ ((Coordinates.ord P c).point i) :=
    Packed.ground_packed inf _ ((Ordinal.card_le_card i.toOrd.property.le).trans h)
  clear size
  induction n with
  | zero => exact pt
  | succ n ih =>
    intro x
    let t : c.ToType × Args c n := x
    exact Packed.pair inf (pt t.1) (ih t.2)

/-- Number of arguments after the first, in each relation slot. -/
def arity : ℕ → ℕ
  | 5 | 9 | 15 | 17 | 18 | 23 | 24 | 26 => 2
  | 8 | 10 | 11 | 12 | 13 | 14 | 21 | 25 | 28 => 1
  | 16 | 30 => 4
  | 29 => 3
  | 31 => 6
  | _ => 0

def typed (d : ℕ → Bool) : Test → Bool
  | .ordinal i => d i
  | .eq i j | .lt i j => d i && d j
  | .has r i js => decide (5 ≤ r ∧ r < 32 ∧ js.length = arity r) && (i :: js).all d
  | .neg t => typed d t
  | .and t u | .or t u | .imp t u | .iff t u => typed d t && typed d u
  | .all a i t | .ex a i t => d a && decide (50 ≤ i) && typed (Function.update d i true) t

def grd (a : O) (i : a.ToType) := i.toOrd.val

def agree (x y : Value P) := (xᶜ ⊔ y) ⊓ (yᶜ ⊔ x)

def eval (g : Data P) (v : Vals) : Test → Value P
  | .ordinal _ => ⊤
  | .eq i j => Value.const P (v i = v j)
  | .lt i j => Value.const P (v i < v j)
  | .has r i js => g r (v i :: js.map v)
  | .neg t => (eval g v t)ᶜ
  | .and t u => eval g v t ⊓ eval g v u
  | .or t u => eval g v t ⊔ eval g v u
  | .imp t u => (eval g v t)ᶜ ⊔ eval g v u
  | .iff t u => agree (eval g v t) (eval g v u)
  | .all a i t => ⨅ x : (v a).ToType, eval g (Function.update v i (grd _ x)) t
  | .ex a i t => ⨆ x : (v a).ToType, eval g (Function.update v i (grd _ x)) t

/-- A representation invariant for the current stack of bound variables. -/
structure Sync (c : O) (d : ℕ → Bool) (v : Vals) (g : Data P) (w : ℕ → Obj P) : Prop where
  ord : ∀ i, d i → w i = ground P (v i)
  bound : ∀ i, d i → v i < c
  grid : ∀ r, 5 ≤ r → r < 32 → ∀ x xs, xs.length = arity r →
    (∀ a ∈ x :: xs, a < c) → trace (w r) (x :: xs) = g r (x :: xs)

theorem Sync.push {d : ℕ → Bool} {v : Vals} {g : Data P}
    {s : ℕ → α} {e : α → Obj P} (h : Sync c d v g (e ∘ s))
    {a i : ℕ} (ha : d a) (hi : 50 ≤ i) (x : (v a).ToType) :
    Sync c (Function.update d i true) (Function.update v i (grd _ x)) g
      (Matrix.add e (below P (v a) x) ∘ Function.update (some ∘ s) i none) where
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
  grid r m n x xs l k := by
    have ne : r ≠ i := by omega
    simpa [ne] using h.grid r m n x xs l k

theorem ground_eq_val (a b : O) :
    (ground P a =ᴮ ground P b) = Value.const P (a = b) := by
  apply Value.ext
  intro p
  exact ⟨point_value,fun e => (show a = b from e) ▸ eq_refl _ _⟩

theorem ground_lt_val (a b : O) :
    (ground P a ∈ᴮ ground P b) = Value.const P (a < b) :=
  Value.ext fun p => ⟨lt_of_mem,fun e => mem_lt e p⟩

theorem compile {d : ℕ → Bool} {v : Vals} {g : Data P} {s : ℕ → α} {e : α → Obj P}
    {t : Test} (ty : typed d t) (h : Sync c d v g (e ∘ s)) :
    truth (t.compile s) e = eval g v t := by
  have ord (i) (m : d i) : e (s i) = ground P (v i) := h.ord i m
  induction t generalizing α d v with
  | ordinal i =>
    rw [Test.compile,truth_ordinal,ord i ty,eval]
    exact top_unique fun p _ => (ordinal_iff ..).mpr (ground_ord _ _)
  | eq i j =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ord i ty.1,ord j ty.2,ground_eq_val,eval]
  | lt i j =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ord i ty.1,ord j ty.2,ground_lt_val,eval]
  | has r i js =>
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ty
    obtain ⟨⟨m,n,z⟩,a⟩ := ty
    have b : ∀ x ∈ v i :: js.map v, x < c := by
      intro x hx
      change x ∈ List.map v (i :: js) at hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h.bound _ (a _ hj)
    have eq : js.map (e ∘ s) = (js.map v).map (ground P) := by
      rw [List.map_map]
      exact List.map_congr_left (fun j hj => ord j (a j (List.mem_cons_of_mem _ hj)))
    rw [Test.compile,member_ok,List.map_map,eq,ord i (a i (by simp)),eval]
    exact h.grid r m n _ _ (by simpa) b
  | neg t ih =>
    rw [Test.compile,truth,ih ty h ord,eval]
  | and t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth,ih ty.1 h ord,jh ty.2 h ord,eval]
  | or t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth_or,ih ty.1 h ord,jh ty.2 h ord,eval]
  | imp t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth_imp,ih ty.1 h ord,jh ty.2 h ord,eval]
  | iff t u ih jh =>
    rw [typed,Bool.and_eq_true] at ty
    rw [Test.compile,truth,truth_imp,truth_imp,ih ty.1 h ord,jh ty.2 h ord,eval,agree]
  | all a i t ih =>
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [Test.compile,truth_all_family e _ _ _ ((ord a ha).trans (ground_eq ..)),eval]
    exact iInf_congr fun x => ih t' (h.push ha hi x) (h.push ha hi x).ord
  | ex a i t ih =>
    simp only [typed,Bool.and_eq_true,decide_eq_true_eq] at ty
    obtain ⟨⟨ha,hi⟩,t'⟩ := ty
    rw [Test.compile,truth_ex _ _ e _ ((ord a ha).trans (ground_eq ..)),eval]
    exact iSup_congr fun x => ih t' (h.push ha hi x) (h.push ha hi x).ord

def base (i : ℕ) : Bool := decide (i < 5)

theorem guard_typed : typed base Bounded.guard := by rfl

set_option maxHeartbeats 1000000 in
theorem tests_typed : typed base (Syntax.Decoder.tests Bounded.LookupCode.check) := by rfl

end
end Moore.PsiBool
