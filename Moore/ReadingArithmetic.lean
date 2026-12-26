import Moore.ReadingPsi

/-!
# Eliminating the natural arithmetic from the decoder

The only operations beyond order and graph membership in the reading
checks are the predecessor in the start test and the two bit addresses in
a presentation. Two ternary relations on ω, with bounded recursion laws,
supply the arithmetic. The pairing is Lean's square-shell pairing.
-/
namespace Moore.Reading.Check.Arithmetic
open Moore.Syntax Set Ordinal
noncomputable section

def Zero (n : ℕ) : Prop := ∀ i : ℕ, ¬i < n

def Next (i j : ℕ) : Prop := i < j ∧ ∀ k : ℕ, i < k → ¬k < j

theorem zero_iff {n : ℕ} : Zero n ↔ n = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos (h 0),fun h i => by omega⟩

theorem next_iff {i j : ℕ} : Next i j ↔ i + 1 = j := by
  refine ⟨fun h => ?_,fun e => ⟨by omega,fun k hk => by omega⟩⟩
  have := h.2 (i+1) (by omega)
  have := h.1
  omega

theorem start_iff (s : ℕ) (x : Set ℕ) :
    (Zero s ∨ ∃ k : ℕ, k ∈ x ∧ Next k s) ↔ s = 0 ∨ s - 1 ∈ x := by
  rw [zero_iff]
  constructor
  · rintro (h|⟨k,hk,h⟩)
    · exact Or.inl h
    · rw [← next_iff.mp h]
      exact Or.inr (by simpa using hk)
  · rintro (h|h)
    · exact Or.inl h
    · by_cases e : s = 0
      · exact Or.inl e
      exact Or.inr ⟨_,h,next_iff.mpr (by omega)⟩

abbrev Triple := ℕ → ℕ → ℕ → Prop

def Laws (plus times : Triple) : Prop :=
  (∀ i j k, Zero j → (plus i j k ↔ i = k)) ∧
  (∀ i j j' k, Next j j' → (plus i j' k ↔ ∃ v, plus i j v ∧ Next v k)) ∧
  (∀ i j k, Zero j → (times i j k ↔ Zero k)) ∧
  ∀ i j j' k, Next j j' → (times i j' k ↔ ∃ v, times i j v ∧ plus v i k)

theorem laws_iff {plus times : Triple} : Laws plus times ↔
    (∀ i j k, plus i j k ↔ i + j = k) ∧ (∀ i j k, times i j k ↔ i * j = k) := by
  constructor
  · rintro ⟨az,as',mz,ms⟩
    have plus_ok (i j k) : plus i j k ↔ i + j = k := by
      induction j generalizing k with
      | zero => exact az i 0 k (zero_iff.mpr rfl)
      | succ j ih =>
        rw [as' i j _ k (next_iff.mpr rfl)]
        simp only [ih,next_iff,exists_eq_left',Nat.add_succ]
    refine ⟨plus_ok,?_⟩
    intro i j k
    induction j generalizing k with
    | zero => rw [mz i 0 k (zero_iff.mpr rfl),zero_iff,Nat.mul_zero,eq_comm]
    | succ j ih =>
      rw [ms i j _ k (next_iff.mpr rfl)]
      simp only [ih,plus_ok,exists_eq_left',Nat.mul_succ]
  · rintro ⟨ha,hm⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j k hj
      rw [ha,zero_iff.mp hj,add_zero]
    · intro i j j' k hj
      rw [← next_iff.mp hj]
      simp only [ha,next_iff,exists_eq_left',Nat.add_succ]
    · intro i j k hj
      rw [hm,zero_iff.mp hj,Nat.mul_zero,zero_iff,eq_comm]
    · intro i j j' k hj
      rw [← next_iff.mp hj]
      simp only [hm,ha,exists_eq_left',Nat.mul_succ]

def graph (r : H) : Triple := fun i j k =>
  (Repr.naturals.prod (Repr.naturals.prod Repr.naturals)).memRel r (i,j,k)

theorem graph_onto : Function.Surjective graph := by
  intro g
  obtain ⟨r,hr⟩ := (Repr.naturals.prod (Repr.naturals.prod Repr.naturals)).represent
    (fun t => g t.1 t.2.1 t.2.2)
  exact ⟨r,funext fun i => funext fun j => funext fun k => propext (hr (i,j,k))⟩

theorem laws_exist : ∃ p m : H, Laws (graph p) (graph m) := by
  obtain ⟨p,hp⟩ := graph_onto (fun i j k => i + j = k)
  obtain ⟨m,hm⟩ := graph_onto (fun i j k => i * j = k)
  exact ⟨p,m,by rw [laws_iff,hp,hm]; exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩

def Pairing (plus times : Triple) (i j k : ℕ) : Prop :=
  (i < j ∧ ∃ v, times j j v ∧ plus v i k) ∨
  (¬i < j ∧ ∃ v w, times i i v ∧ plus v i w ∧ plus w j k)

def Even (plus times : Triple) (i j k : ℕ) : Prop :=
  ∃ v, Pairing plus times i j v ∧ plus v v k

def Odd (plus : Triple) (i k : ℕ) : Prop :=
  ∃ v, plus i i v ∧ Next v k

variable {plus times : Triple}

theorem pairing_iff (h : Laws plus times) (i j k : ℕ) :
    Pairing plus times i j k ↔ Nat.pair i j = k := by
  obtain ⟨ha,hm⟩ := laws_iff.mp h
  by_cases e : i < j <;> simp [Pairing,Nat.pair,ha,hm,e]

theorem even_iff (h : Laws plus times) (i j k : ℕ) :
    Even plus times i j k ↔ 2 * Nat.pair i j = k := by
  simp [Even,pairing_iff h,(laws_iff.mp h).1,two_mul]

theorem odd_iff (h : Laws plus times) (i k : ℕ) :
    Odd plus i k ↔ 2 * i + 1 = k := by
  simp [Odd,next_iff,(laws_iff.mp h).1,two_mul]

def Present {c : O} (plus times : Triple) (R : Graphs c) (A : Set I) (δ d : I) : Prop :=
  (∀ n j, R.enum δ n j → j < d) ∧
  (∀ j < d, ∃ n, R.enum δ n j) ∧
  (∀ m n j, R.enum δ n j → R.enum δ m j → m = n) ∧
  (∀ m n i j, R.enum δ m i → R.enum δ n j →
    (i < j ↔ ∃ k, Even plus times m n k ∧ R.bit δ k)) ∧
  ∀ n j, R.enum δ n j → (j ∈ A ↔ ∃ k, Odd plus n k ∧ R.bit δ k)

theorem present_iff {c : O} (h : Laws plus times) (R : Graphs c) (A : Set I) (δ d : I) :
    Present plus times R A δ d ↔ R.Pres A δ d := by
  simp [Present,Graphs.Pres,even_iff h,odd_iff h]

end
end Moore.Reading.Check.Arithmetic
