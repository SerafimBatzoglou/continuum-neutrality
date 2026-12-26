import PaperII.HighRandomParam

/-! # A signed charge on the coin algebra

Summably accurate maximizers give an exact maximizer by lower limits of
the tail unions. Each argument uses only countably many comparisons.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}

open scoped Topology
variable {N : ℕ} {S : ℕ → Random.Event X}

def charge (N : ℕ) (a b : Random.Event X) := (N : ℝ) * vol (a ⊓ b) - vol b

theorem vol_mod (a b : Random.Event X) :
    vol (a ⊔ b) + vol (a ⊓ b) = vol a + vol b := by
  rw [vol_sup,add_assoc,inf_comm,vol_diff]

theorem charge_mod (N : ℕ) (a b c : Random.Event X) :
    charge N a (b ⊔ c) + charge N a (b ⊓ c) = charge N a b + charge N a c := by
  have eq : a ⊓ (b ⊓ c) = (a ⊓ b) ⊓ (a ⊓ c) := by
    rw [← inf_assoc (a ⊓ b) a c, inf_eq_left.mpr inf_le_left, inf_assoc]
  unfold charge
  rw [eq,inf_sup_left]
  linarith only [congrArg (fun x => (N:ℝ) * x) (vol_mod (a ⊓ b) (a ⊓ c)),vol_mod b c]

theorem charge_compl (N : ℕ) (a b : Random.Event X) :
    charge N a bᶜ = charge N a ⊤ - charge N a b := by
  have h := charge_mod N a bᶜ b
  rw [sup_comm,inf_comm,sup_compl_eq_top,inf_compl_eq_bot] at h
  have z : charge N a ⊥ = 0 := by simp [charge]
  rw [z, add_zero] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem vol_up (h : Monotone S) : Tendsto (fun n => vol (S n)) atTop (𝓝 (vol (⨆ n, S n))) := by
  have b : BddAbove (range fun n => vol (S n)) := ⟨1, by rintro x ⟨i,rfl⟩;exact vol_one _⟩
  have eq : vol (⨆ n, S n) = ⨆ n, vol (S n) := by
    refine le_antisymm ?_ (ciSup_le (fun n => vol_mono (le_iSup S n)))
    rw [vol_finite]
    apply ciSup_le
    intro s
    have j : (⨆ i : s, S i.val) ≤ S (s.sup id) :=
      iSup_le fun i => h (Finset.le_sup (f := id) i.property)
    exact (vol_mono j).trans (le_ciSup b (s.sup id))
  rw [eq]
  exact tendsto_atTop_ciSup (vol_mono.comp h) b

theorem charge_up (N : ℕ) (a : Random.Event X) (h : Monotone S) :
    Tendsto (fun n => charge N a (S n)) atTop (𝓝 (charge N a (⨆ n, S n))) := by
  unfold charge
  rw [inf_iSup_eq]
  exact ((vol_up (S := fun n => a ⊓ S n) (fun _ _ l => inf_le_inf_left a (h l))).const_mul _).sub
    (vol_up h)

theorem charge_down (N : ℕ) (a : Random.Event X) (h : Antitone S) :
    Tendsto (fun n => charge N a (S n)) atTop (𝓝 (charge N a (⨅ n, S n))) := by
  have k : Monotone fun n => (S n)ᶜ := fun _ _ l => compl_le_compl (h l)
  simpa only [← charge_compl, compl_compl,compl_iSup] using
    (tendsto_const_nhds (x := charge N a ⊤)).sub (charge_up N a k)

def cost (k : ℕ) : ℝ := (1/2 : ℝ)^k

theorem cost_pos (k) : 0 < cost k := by unfold cost; positivity
theorem twice (k) : 2 * cost (k+1) = cost k := by unfold cost; rw [pow_succ]; ring

section
variable {Z : Type} [CompleteLattice Z]
def block (R : ℕ → Z) (m : ℕ) : ℕ → Z
  | 0 => R m
  | n+1 => block R m n ⊔ R (m+n+1)

def tailUnion (R : ℕ → Z) (m : ℕ) := ⨆ n, block R m n

def lasting (R : ℕ → Z) := ⨅ m, tailUnion R m

theorem block_incr (R : ℕ → Z) (m : ℕ) : Monotone (block R m) :=
  monotone_nat_of_le_succ (fun n => by rw [block]; exact le_sup_left)

theorem single_block (R : ℕ → Z) (m n : ℕ) : R (m+n) ≤ block R m n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [block]; exact le_sup_right

theorem tail_anti (R : ℕ → Z) : Antitone (tailUnion R) := by
  intro m k l
  have y (i : ℕ) (d : m ≤ i) : R i ≤ tailUnion R m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le d
    exact (single_block R m n).trans (le_iSup _ n)
  apply iSup_le
  intro n
  induction n with
  | zero => exact y k l
  | succ n h => rw [block];exact sup_le h (y _ (by omega))

end

theorem optimal
    (near : ∀ k, charge N a b ≤ charge N a (S k) + cost k)
    (test : ∀ m n, charge N a (block S m n ⊓ S (m+n+1)) ≤
      charge N a (S (m+n+1)) + cost (m+n+1)) :
    charge N a b ≤ charge N a (lasting S) := by
  have step (m n) : charge N a b + 2 * cost (m+n+1) ≤
      charge N a (block S m n) + 2 * cost m := by
    induction n with
    | zero => rw [Nat.add_zero,twice,block]; linarith only [near m]
    | succ n h =>
      rw [block, twice, Nat.add_succ]
      linarith only [h, test m n, charge_mod N a (block S m n) (S (m+n+1))]
  have each (m : ℕ) : charge N a b ≤ charge N a (tailUnion S m) + 2 * cost m := by
    apply ge_of_tendsto ((charge_up N a (block_incr S m)).add_const _)
    exact Eventually.of_forall fun n => by linarith only [step m n,cost_pos (m+n+1)]
  have z : Tendsto cost atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have k := (charge_down N a (tail_anti S)).add (z.const_mul 2)
  rw [mul_zero,add_zero] at k
  exact ge_of_tendsto k (Eventually.of_forall each)

end
end PaperII.HighRandom
