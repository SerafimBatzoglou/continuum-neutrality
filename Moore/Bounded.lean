import Moore.HReading

/-!
A compiler for bounded formulas with named variables, hierarchically
nested finite tuples, and arbitrary variables as quantifier bounds.
Every variable is interpreted by an element of H(ω₂).
-/
namespace Moore.Bounded
noncomputable section
open Continuum.FiniteHeight Continuum.Language
open Moore.Syntax Moore.Reading Moore.Reading.Check
open Ordinal

/-- A nonempty tuple is represented by a right-associated product. -/
def tuple (x : H) : List H → H
  | [] => x
  | y :: ys => pair x (tuple y ys)

def Has (R x : H) (xs : List H) := mem (tuple x xs) R

theorem pair_component (x y : H) : ∃ u, mem u (pair x y) ∧ mem y u :=
  ⟨duo x y,(duo_valid (duo x x) (duo x y)).2.1,(duo_valid x y).2.1⟩

def nested {α : Type} (z x : α) (xs : List α) : Matrix α :=
  match xs with
  | [] => .eq z x
  | y :: ys =>
    let up : α → Option (Option α) := some ∘ some
    .ex z (.ex none ((Matrix.pair (up z) (up x) none).and
      (nested none (up y) (ys.map up))))
termination_by xs.length
decreasing_by simp [*]

theorem nested_ok {α : Type} (z x : α) (xs : List α) (v : α → H) :
    (nested z x xs).eval mem v ↔ v z = tuple (v x) (xs.map v) := by
  match xs with
  | [] => simp [nested,tuple]
  | y :: ys =>
    rw [nested]
    simp only [Matrix.eval_ex,Matrix.add_some,Matrix.add_none,Matrix.eval_and,
      Matrix.eval_pair,List.map_cons,tuple,Function.comp_apply]
    let up : α → Option (Option α) := some ∘ some
    have eq (a b : H) : (nested none (up y) (ys.map up)).eval mem
        (Matrix.add (Matrix.add v a) b) ↔ b = tuple (v y) (ys.map v) := by
      rw [nested_ok]
      rw [List.map_map]
      rfl
    constructor
    · rintro ⟨a,_,b,_,p,h⟩
      rw [pair_eq p,(eq _ _).mp h]
    · intro h
      obtain ⟨a,u,f⟩ := pair_component (v x) (tuple (v y) (ys.map v))
      exact ⟨a,h.symm ▸ u,_,f,by rw [h]; exact pair_valid _ _,(eq _ _).mpr rfl⟩
termination_by xs.length
decreasing_by simp [*]

def member {α : Type} (r x : α) (xs : List α) : Matrix α :=
  .ex r (nested none (some x) (xs.map some))

theorem member_ok {α : Type} (r x : α) (xs : List α) (v : α → H) :
    (member r x xs).eval mem v ↔ Has (v r) (v x) (xs.map v) := by
  rw [member,Matrix.eval_ex]
  simp only [nested_ok,Matrix.add_none,Matrix.add_some,List.map_map]
  change (∃ z, mem z (v r) ∧ z = tuple (v x) (xs.map v)) ↔ _
  simp [Has]

theorem mem_repr {X : Type} (r : Check.Repr X) (z : H) (x : X) :
    r.memRel z x ↔ mem (r.code x) z := by
  simp [Repr.memRel,r.exact]

inductive Test
  | ordinal (i : ℕ)
  | eq (i j : ℕ)
  | lt (i j : ℕ)
  | has (r x : ℕ) (xs : List ℕ)
  | neg (p : Test)
  | and (p q : Test)
  | or (p q : Test)
  | imp (p q : Test)
  | iff (p q : Test)
  | all (d i : ℕ) (p : Test)
  | ex (d i : ℕ) (p : Test)

namespace Test

def All (d : H) (P : H → Prop) := ∀ x, mem x d → P x
def Ex (d : H) (P : H → Prop) := ∃ x, mem x d ∧ P x

def eval (v : ℕ → H) : Test → Prop
  | .ordinal i => Checks.Ord mem (v i)
  | .eq i j => v i = v j
  | .lt i j => mem (v i) (v j)
  | .has r x xs => Has (v r) (v x) (xs.map v)
  | .neg p => ¬p.eval v
  | .and p q => p.eval v ∧ q.eval v
  | .or p q => p.eval v ∨ q.eval v
  | .imp p q => p.eval v → q.eval v
  | .iff p q => p.eval v ↔ q.eval v
  | .all d i p => All (v d) fun x => p.eval (Function.update v i x)
  | .ex d i p => Ex (v d) fun x => p.eval (Function.update v i x)

def compile {α : Type} (v : ℕ → α) : Test → Matrix α
  | .ordinal i => .ordinal (v i)
  | .eq i j => .eq (v i) (v j)
  | .lt i j => .mem (v i) (v j)
  | .has r x xs => member (v r) (v x) (xs.map v)
  | .neg p => (p.compile v).neg
  | .and p q => (p.compile v).and (q.compile v)
  | .or p q => (p.compile v).or (q.compile v)
  | .imp p q => (p.compile v).imp (q.compile v)
  | .iff p q => .and ((p.compile v).imp (q.compile v)) ((q.compile v).imp (p.compile v))
  | .all d i p => .all (v d) (p.compile (Function.update (some ∘ v) i none))
  | .ex d i p => .ex (v d) (p.compile (Function.update (some ∘ v) i none))

theorem compile_ok (p : Test) {α : Type} (v : ℕ → α) (e : α → H) :
    (p.compile v).eval mem e ↔ p.eval (e ∘ v) := by
  have lift {α : Type} (v : ℕ → α) (e : α → H) (i : ℕ) (x : H) :
      Matrix.add e x ∘ Function.update (some ∘ v) i none = Function.update (e ∘ v) i x := by
    funext k
    by_cases h : k = i <;> simp [h]
  induction p generalizing α with
  | all d i p ih => simp only [compile,eval,All,Matrix.eval_all,ih,lift,Function.comp_apply]
  | ex d i p ih => simp only [compile,eval,Ex,Matrix.eval_ex,ih,lift,Function.comp_apply]
  | iff p q ih jh => simp only [compile,eval,Matrix.eval_and,Matrix.eval_imp,ih,jh,iff_iff_implies_and_implies]
  | _ => simp [compile,eval,member_ok, *]

theorem all_by {A : Type} {z : H} (f : A → H) (hz : ∀ y, mem y z ↔ ∃ x, f x = y)
    (P : H → Prop) : All z P ↔ ∀ x, P (f x) := by
  refine ⟨fun h x => h _ ((hz _).mpr ⟨x,rfl⟩),?_⟩
  intro h y hy
  obtain ⟨x,rfl⟩ := (hz _).mp hy
  exact h x

theorem ex_by {A : Type} {z : H} (f : A → H) (hz : ∀ y, mem y z ↔ ∃ x, f x = y)
    (P : H → Prop) : Ex z P ↔ ∃ x, P (f x) := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,rfl⟩ := (hz _).mp hy
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(hz _).mpr ⟨x,rfl⟩,h⟩

def num (n : ℕ) := val (number n)

theorem nrange (x : H) : mem x (zeroHeight 1) ↔ ∃ n, num n = x := by
  rw [← omega_val]
  constructor
  · intro h
    have u : mem x mu := by
      apply (ordinal_iff _).mp (ord_valid (s := (by rw [card_omega,base_one] : (ω₁ : Ordinal.{0}).card ≤ base 1))) |>.isTransitive
      exact (val_range _).mpr ⟨firstLimit,rfl⟩
      exact h
    obtain ⟨i,rfl⟩ := (val_range _).mp u
    obtain ⟨n,rfl⟩ := (finite_val i).mp ((val_lt _ _).mp h)
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact (val_lt _ _).mpr ((finite_val _).mpr ⟨n,rfl⟩)

theorem al (P : H → Prop) : All mu P ↔ ∀ i, P (val i) := all_by _ val_range P
theorem el (P : H → Prop) : Ex mu P ↔ ∃ i, P (val i) := ex_by _ val_range P
theorem an (P : H → Prop) : All (zeroHeight 1) P ↔ ∀ n, P (num n) := all_by _ nrange P
theorem en (P : H → Prop) : Ex (zeroHeight 1) P ↔ ∃ n, P (num n) := ex_by _ nrange P

theorem num_lt (i j) : mem (num i) (num j) ↔ i < j := by
  rw [num,num,val_lt,number,number,OrderIso.lt_iff_lt,Subtype.mk_lt_mk]
  exact Nat.cast_lt

theorem num_eq (i j) : num i = num j ↔ i = j := Repr.naturals.inject.eq_iff

variable {c : O} (h : c < ω_ 2)

def atOrd := Continuum.FiniteHeight.ord c (Repr.small h)
def pt (x : c.ToType) := Continuum.FiniteHeight.ord x.toOrd.val
  ((Ordinal.card_le_card x.toOrd.property.le).trans (Repr.small h))

theorem point_range (y : H) : mem y (atOrd h) ↔ ∃ x, pt h x = y := by
  constructor
  · intro hy
    obtain ⟨a,lt,rfl⟩ := member_ord hy
    refine ⟨ToType.mk ⟨a,lt⟩,Subtype.ext ?_⟩
    simp [pt,ToType.toOrd,Continuum.FiniteHeight.ord]
  · rintro ⟨x,rfl⟩
    exact mem_ord.mpr x.toOrd.property

theorem ax (P : H → Prop) : All (atOrd h) P ↔ ∀ x, P (pt h x) :=
  all_by _ (point_range h) P
theorem exx (P : H → Prop) : Ex (atOrd h) P ↔ ∃ x, P (pt h x) :=
  ex_by _ (point_range h) P
theorem pt_lt (x y) : mem (pt h x) (pt h y) ↔ x < y :=
  mem_ord.trans ToType.mk.symm.lt_iff_lt
theorem pt_eq (x y) : pt h x = pt h y ↔ x = y := (Repr.points h).inject.eq_iff
theorem pt_val (x i) : mem (pt h x) (val i) ↔ x.toOrd.val < i.toOrd.val := mem_ord
theorem pt_mu (x) : mem (pt h x) mu ↔ x.toOrd.val < ω₁ := mem_ord
theorem pt_ord {d : O} (hd : d < ω_ 2) (x) :
    mem (pt h x) (atOrd hd) ↔ x.toOrd.val < d := mem_ord

end Test
end
end Moore.Bounded
