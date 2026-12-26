import Moore.NoCH
import Continuum.FiniteHeight

/-!
A bounded relational language on the first uncountable ordinal.
The back end has only membership, equality and bounded quantifiers.
The final two blocks range over H(ω₂). A single additional slot is
interpreted by the named constant ω₁.
-/
namespace Moore.Syntax
noncomputable section
open Continuum.FiniteHeight Continuum.Language
open Cardinal Ordinal Branches

abbrev H := V 1

theorem base_one : base 1 = ℵ₁ := by simp [base]

theorem universe_eq : In 1 = Continuum.Height.At (ℵ_ 2) := by
  rw [height]
  simp [base]

def mu : H := ord ω₁ (by rw [card_omega,base_one])

def val (x : Level) : H := ord x.toOrd.val
  ((Ordinal.card_le_card x.toOrd.property.le).trans (by rw [card_omega,base_one]))

theorem val_lt (x y : Level) : mem (val x) (val y) ↔ x < y :=
  mem_ord.trans ToType.mk.symm.lt_iff_lt

theorem val_inj : Function.Injective val := by
  intro x y eq
  exact le_antisymm (le_of_not_gt fun h =>
    (show ¬ mem (val y) (val y) from (val_lt _ _).not.mpr (lt_irrefl _))
      (eq ▸ (val_lt y x).mpr h))
    (le_of_not_gt fun h =>
      (show ¬ mem (val x) (val x) from (val_lt _ _).not.mpr (lt_irrefl _))
        (eq.symm ▸ (val_lt x y).mpr h))

theorem val_range (x : H) : mem x mu ↔ ∃ i, val i = x := by
  constructor
  · intro h
    obtain ⟨a,lt,rfl⟩ := member_ord h
    refine ⟨ToType.mk ⟨a,lt⟩,Subtype.ext ?_⟩
    simp [val,Continuum.FiniteHeight.ord,ToType.toOrd]
  · rintro ⟨i,rfl⟩
    exact mem_ord.mpr i.toOrd.property

def read (z : H) (i j : Level) := Checks.Link mem z (val i) (val j)
abbrev Rel := Level → Level → Prop

theorem read_onto : Function.Surjective read := by
  intro R
  let D := {p : Level × Level | R p.1 p.2}
  have sz : #D ≤ base 1 := by
    apply (mk_subtype_le _).trans
    rw [mk_prod,Cardinal.lift_id,level_card,base_one,
      mul_eq_self aleph0_lt_aleph_one.le]
  obtain ⟨f,hf⟩ := collect (m := 1) (fun p : D => pair (val p.val.1) (val p.val.2)) sz
  refine ⟨f,funext fun i => funext fun j => propext ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,eq⟩
    obtain ⟨p,e⟩ := (hf z).mp hz
    obtain ⟨a,b⟩ := pair_inj (e.trans (pair_eq eq))
    rw [← val_inj a,← val_inj b]
    exact p.property
  · intro h
    exact ⟨_,(hf _).mpr ⟨⟨(i,j),h⟩,rfl⟩,pair_valid _ _⟩

theorem small_omega : (ω : Ordinal.{0}) < ω₁ := by
  rw [← ord_aleph0,← ord_aleph,ord_lt_ord]
  exact aleph0_lt_aleph_one
def firstLimit : Level := ToType.mk ⟨ω,small_omega⟩

theorem omega_val : val firstLimit = zeroHeight 1 := by
  apply Subtype.ext
  rw [zero_val]
  simp [val,firstLimit,ToType.toOrd,Continuum.FiniteHeight.ord]
  rfl

def number (n : ℕ) : Level := ToType.mk ⟨n,(natCast_lt_omega0 n).trans small_omega⟩

theorem finite_val (i : Level) : i < firstLimit ↔ ∃ n, number n = i := by
  rw [← ToType.mk.symm.lt_iff_lt]
  simp only [firstLimit,OrderIso.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨n,e⟩ := Ordinal.lt_omega0.mp (show i.toOrd.val < ω from h)
    refine ⟨n,ToType.mk.symm.injective (Subtype.ext ?_)⟩
    simpa [number,ToType.toOrd] using e.symm
  · rintro ⟨n,rfl⟩
    simp only [number,OrderIso.symm_apply_apply]
    exact natCast_lt_omega0 n

inductive Q (R : Type)
  | rel (r : R) (i j : ℕ)
  | eq (i j : ℕ)
  | lt (i j : ℕ)
  | fin (i : ℕ)
  | neg (p : Q R)
  | and (p q : Q R)
  | or (p q : Q R)
  | imp (p q : Q R)
  | all (i : ℕ) (p : Q R)
  | ex (i : ℕ) (p : Q R)

namespace Q
variable {R : Type}

def eval (r : R → Rel) (v : ℕ → Level) : Q R → Prop
  | .rel a i j => r a (v i) (v j)
  | .eq i j => v i = v j
  | .lt i j => v i < v j
  | .fin i => v i < firstLimit
  | .neg p => ¬p.eval r v
  | .and p q => p.eval r v ∧ q.eval r v
  | .or p q => p.eval r v ∨ q.eval r v
  | .imp p q => p.eval r v → q.eval r v
  | .all i p => ∀ x, p.eval r (Function.update v i x)
  | .ex i p => ∃ x, p.eval r (Function.update v i x)

def compile {α : Type} (m o : α) (r : R → α) (v : ℕ → α) : Q R → Matrix α
  | .rel a i j => .link (r a) (v i) (v j)
  | .eq i j => .eq (v i) (v j)
  | .lt i j => .mem (v i) (v j)
  | .fin i => .mem (v i) o
  | .neg p => (p.compile m o r v).neg
  | .and p q => (p.compile m o r v).and (q.compile m o r v)
  | .or p q => (p.compile m o r v).or (q.compile m o r v)
  | .imp p q => (p.compile m o r v).imp (q.compile m o r v)
  | .all i p => .all m (p.compile (some m) (some o) (some ∘ r)
      (Function.update (some ∘ v) i none))
  | .ex i p => .ex m (p.compile (some m) (some o) (some ∘ r)
      (Function.update (some ∘ v) i none))

theorem lift_values {α : Type} (v : ℕ → α) (e : α → H) {f : ℕ → Level}
    (h : ∀ k, e (v k) = val (f k)) (i : ℕ) (x : Level) (k : ℕ) :
    Matrix.add e (val x) (Function.update (some ∘ v) i none k) =
      val (Function.update f i x k) := by
  by_cases eq : k = i <;> simp [eq,h]

theorem compile_ok (p : Q R) (s : R → Rel) {α : Type} (m o : α) (r : R → α)
    (v : ℕ → α) (e : α → H) (f : ℕ → Level) (hm : e m = mu)
    (ho : e o = zeroHeight 1) (hr : ∀ a, read (e (r a)) = s a)
    (hv : ∀ i, e (v i) = val (f i)) :
    (p.compile m o r v).eval mem e ↔ p.eval s f := by
  induction p generalizing α f with
  | rel a i j => simp only [compile,Matrix.eval_link,hv,eval,← hr a]; rfl
  | eq i j => simp [compile,eval,hv,val_inj.eq_iff]
  | lt i j => simp [compile,eval,hv,val_lt]
  | fin i => simp [compile,eval,hv,ho,← omega_val,val_lt]
  | neg p ih => exact (Matrix.eval_neg ..).trans (not_congr (ih m o r v e f hm ho hr hv))
  | and p q ih jh => exact (Matrix.eval_and ..).trans (and_congr (ih m o r v e f hm ho hr hv) (jh m o r v e f hm ho hr hv))
  | or p q ih jh => exact (Matrix.eval_or ..).trans (or_congr (ih m o r v e f hm ho hr hv) (jh m o r v e f hm ho hr hv))
  | imp p q ih jh => exact (Matrix.eval_imp ..).trans (imp_congr (ih m o r v e f hm ho hr hv) (jh m o r v e f hm ho hr hv))
  | all i p ih =>
    rw [compile,Matrix.eval_all,eval,hm]
    constructor
    · intro h x
      exact (ih (some m) (some o) (some ∘ r) (Function.update (some ∘ v) i none) (Matrix.add e (val x)) (Function.update f i x) hm ho hr (lift_values v e hv i x)).mp
        (h _ ((val_range _).mpr ⟨x,rfl⟩))
    · intro h z hz
      obtain ⟨x,rfl⟩ := (val_range _).mp hz
      exact (ih (some m) (some o) (some ∘ r) (Function.update (some ∘ v) i none) (Matrix.add e (val x)) (Function.update f i x) hm ho hr (lift_values v e hv i x)).mpr (h x)
  | ex i p ih =>
    rw [compile,Matrix.eval_ex,eval,hm]
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨x,rfl⟩ := (val_range _).mp hz
      exact ⟨x,(ih (some m) (some o) (some ∘ r) (Function.update (some ∘ v) i none) (Matrix.add e (val x)) (Function.update f i x) hm ho hr (lift_values v e hv i x)).mp k⟩
    · rintro ⟨x,h⟩
      exact ⟨_,(val_range _).mpr ⟨x,rfl⟩,
        (ih (some m) (some o) (some ∘ r) (Function.update (some ∘ v) i none) (Matrix.add e (val x)) (Function.update f i x) hm ho hr (lift_values v e hv i x)).mpr h⟩

end Q

/-- The first slot is the only nonlogical constant. The extra
universal variable ranges over candidates for ω. -/
structure Sentence (U E : Type) [Fintype U] [Fintype E] where
  matrix : Matrix (Unit ⊕ Option U ⊕ E)

variable {U E : Type} [Fintype U] [Fintype E]

def env (u : Option U → H) (e : E → H) : Unit ⊕ Option U ⊕ E → H :=
  Sum.elim (fun _ => mu) (Sum.elim u e)

def Holds (s : Sentence U E) : Prop :=
  ∀ u : Option U → H, ∃ e : E → H, s.matrix.eval mem (env u e)

def close (p : Q (U ⊕ E)) : Sentence U E :=
  let m : Unit ⊕ Option U ⊕ E := .inl ()
  let o : Unit ⊕ Option U ⊕ E := .inr (.inl none)
  let r : U ⊕ E → Unit ⊕ Option U ⊕ E :=
    Sum.elim (fun i => .inr (.inl (some i))) (fun i => .inr (.inr i))
  ⟨(Matrix.omega o).imp (p.compile m o r (fun _ => o))⟩

theorem close_eval (p : Q (U ⊕ E)) (u : Option U → H) (e : E → H) :
    (close p).matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 →
        p.eval (Sum.elim (fun i => read (u (some i))) (fun i => read (e i))) (fun _ => firstLimit)) := by
  unfold close
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff]
  apply forall_congr'
  intro h
  exact p.compile_ok _ _ _ _ _ _ _ rfl h (by intro a; cases a <;> rfl)
    (fun _ => h.trans omega_val.symm)

theorem close_correct (p : Q (U ⊕ E)) :
    Holds (close p) ↔ ∀ u : U → Rel, ∃ e : E → Rel, p.eval (Sum.elim u e) (fun _ => firstLimit) := by
  constructor
  · intro h u
    choose a ha using fun i => read_onto (u i)
    obtain ⟨e,g⟩ := h (Matrix.add a (zeroHeight 1))
    refine ⟨fun i => read (e i),?_⟩
    have g' := (close_eval p _ _).mp g rfl
    simpa only [Matrix.add_some,ha] using g'
  · intro h u
    obtain ⟨b,hb⟩ := h (fun i => read (u (some i)))
    choose e he using fun i => read_onto (b i)
    refine ⟨e,(close_eval _ _ _).mpr (fun _ => ?_)⟩
    simpa only [he] using hb

end
end Moore.Syntax
