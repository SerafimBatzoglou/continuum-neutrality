import Moore.SealNodes
import Moore.PathTemplate

/-!
# A single diamond for all finite products

The code includes the number of coordinates, one bit for each
coordinate and ordinal, and one token for each tuple in a given
dense family. A correct initial guess cannot introduce a spurious
tuple. Only selected tokens need to be below the guessing level.
-/

namespace Moore.PathFamily.Seal
open Branches Set Cardinal
open scoped Classical
noncomputable section

abbrev Tuples := Σ n : ℕ, Fin n → N
abbrev Token := ℕ ⊕ ((ℕ × Level) ⊕ Tuples)
abbrev Code := Token ↪ Level

theorem codes (d : Diamond) : Nonempty Code := by
  have a : #ℕ ≤ (ℵ₁ : Cardinal.{0}) := mk_nat.le.trans aleph0_lt_aleph_one.le
  have b : #N ≤ (ℵ₁ : Cardinal.{0}) := (seg_small d.ch level_card.le).trans_eq level_card
  have c (n : ℕ) : #(Fin n → N) ≤ (ℵ₁ : Cardinal.{0}) := by
    rw [mk_arrow,mk_fintype (Fin n),lift_id,lift_id]
    exact (power_le_power_right b).trans (power_nat_le aleph0_lt_aleph_one.le)
  have prod {x y : Cardinal.{0}} (h : x ≤ ℵ₁) (k : y ≤ ℵ₁) : x * y ≤ ℵ₁ :=
    (mul_le_mul' h k).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
  have plus {x y : Cardinal.{0}} (h : x ≤ ℵ₁) (k : y ≤ ℵ₁) : x + y ≤ ℵ₁ :=
    (add_le_add h k).trans_eq (add_eq_self aleph0_lt_aleph_one.le)
  have tuple : #Tuples ≤ (ℵ₁ : Cardinal.{0}) := by
    rw [Tuples,mk_sigma]
    apply (sum_le_sum _ (fun _ => ℵ₁) c).trans
    rw [sum_const,lift_id,lift_id]
    exact prod a le_rfl
  apply (le_def _ _).mp
  simp only [Token,mk_sum,mk_prod,level_card,lift_id]
  exact plus a (plus (prod a le_rfl) tuple)

def payload {n : ℕ} (p : Fin n → Path) (A : Set (Fin n → N)) : Set Token :=
  {t | match t with
       | .inl k => k = n
       | .inr (.inl (j,i)) => ∃ h : j < n, p ⟨j,h⟩ i = true
       | .inr (.inr w) => ∃ x ∈ A, w = ⟨n,x⟩}

namespace Code
variable (e : Code) (D : Set Level)

def arity : ℕ := if h : ∃ n, e (.inl n) ∈ D then h.choose else 0

def bit (j : ℕ) (i : Level) : Level := e (.inr (.inl (j,i)))

def tuple {n : ℕ} (x : Fin n → N) : Level := e (.inr (.inr ⟨n,x⟩))

def paths (n : ℕ) (j : Fin n) (i : Level) : Bool := decide (e.bit j.val i ∈ D)

def family (n : ℕ) : Set (Fin n → N) := {x | e.tuple x ∈ D}

variable {e D} {n : ℕ} {p : Fin n → Path} {A : Set (Fin n → N)} {δ : Level}
    (guess : D = e '' payload p A ∩ Iio δ)
include guess

theorem decode (t : Token) : e t ∈ D ↔ t ∈ payload p A ∧ e t < δ := by
  rw [guess,mem_inter_iff,e.injective.mem_set_image,mem_Iio]

theorem read_n (h : e (.inl n) < δ) : e.arity D = n := by
  have ex : ∃ k, e (.inl k) ∈ D := ⟨n,(decode guess _).mpr ⟨rfl,h⟩⟩
  rw [arity,dite_eq_left ex]
  exact ((decode guess _).mp ex.choose_spec).1

theorem read_p (h : ∀ (j : Fin n) i, i < δ → e.bit j.val i < δ) (j : Fin n) :
    seg (e.paths D n j) δ = seg (p j) δ := by
  apply seg_eq.mpr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [paths,decide_eq_true_iff,bit,decode guess]
  constructor
  · rintro ⟨⟨_,m⟩,_⟩
    exact m
  exact fun m => ⟨⟨j.isLt,m⟩,h j i hi⟩

theorem read_A (x : Fin n → N) : x ∈ e.family D n ↔ x ∈ A ∧ e.tuple x < δ := by
  change e (.inr (.inr ⟨n,x⟩)) ∈ D ↔ _
  rw [decode guess]
  constructor
  · rintro ⟨⟨z,m,eq⟩,l⟩
    exact ⟨(eq_of_heq (Sigma.mk.inj eq).2).symm ▸ m,l⟩
  exact fun h => ⟨⟨x,h.1,rfl⟩,h.2⟩

end Code
end
end Moore.PathFamily.Seal

