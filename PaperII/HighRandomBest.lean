import PaperII.HighRandomPrior

/-! # Local near-optimal tests and passage to an exact Hahn cut -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

theorem charge_test {f g : Point P → Random.Event X} (a : Track f) (b : Track g)
    (N : ℕ) (z : ℝ) : Located (fun G => z < charge N (f G) (g G)) := by
  by_cases h : N = 0
  · simp only [h,charge,Nat.cast_zero,zero_mul,zero_sub,lt_neg]
    exact b.lt _
  have l : 0 < (N:ℝ) := by positivity
  have e (G) : z < charge N (f G) (g G) ↔
      ∃ r : ℚ, vol (g G) < r ∧ ((r:ℝ)+z) / N < vol (f G ⊓ g G) := by
    unfold charge
    simp only [div_lt_iff₀ l]
    constructor
    · intro i
      obtain ⟨r,y,u⟩ := exists_rat_btwn
        (show vol (g G) < (N:ℝ) * vol (f G ⊓ g G) - z by linarith)
      exact ⟨r,y,by rw [mul_comm];linarith⟩
    rintro ⟨r,y,u⟩
    rw [mul_comm] at u
    linarith
  simp only [e]
  exact Located.some fun r => ((b.lt r).pair ((a.inf b).gt _)).map (fun u => u.1 ∧ u.2)

def Best (D : Data (Cond P X)) (E : Value (Cond P X)) (N : ℕ) (p : P)
    (v : Value (Cond P X)) (ε : ℝ) :=
  ∀ w, Prior D univ w → ∀ᶠ G in generic p,
    charge N (val t E G) (val t w G) ≤ charge N (val t E G) (val t v G) + ε

theorem near_best (D : Data (Cond P X)) (E : Value (Cond P X)) (N k : ℕ) (p : P) :
    ∃ q ≤ p, ∃ v, Prior D univ v ∧ Best t D E N q v (cost k) := by
  let B := {z : ℝ | ∃ q ≤ p, ∃ v, Prior D univ v ∧ ∀ᶠ G in generic q,
    z < charge N (val t E G) (val t v G)}
  have ne : B.Nonempty := by
    refine ⟨-1,p,le_rfl,⊥,Prior.bot,?_⟩
    filter_upwards [(depicts t (⊥ : Value (Cond P X))).eq t Depicts.bot p] with G y
    simp [charge,y]
  have upper : BddAbove B := by
    refine ⟨N,?_⟩
    rintro z ⟨q,_,v,_,u⟩
    obtain ⟨G,l⟩ := u.exists
    exact l.le.trans ((sub_le_self _ (vol_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (vol_one _)))
  have d := half_pos (cost_pos k)
  obtain ⟨r,⟨q,l,v,a,m⟩,b⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup B) d)
  refine ⟨q,l,v,a,?_⟩
  intro w o
  have u := (charge_test (depicts t E).tracked (depicts t w).tracked N (sSup B + cost k/2)).reject
    (p := p) (fun x g y => (lt_add_of_pos_right _ d).not_ge
      (le_csSup upper (show sSup B + cost k/2 ∈ B from ⟨x,g,w,o,y⟩)))
  filter_upwards [m,u.filter_mono (generic_mono l)] with G n e
  linarith only [n,e,b]

variable {S : ℕ → Value (Cond P X)}

theorem depicts_block (S : ℕ → Value (Cond P X)) (m n : ℕ) :
    Depicts (block S m n) (fun G => block (fun k => val t (S k) G) m n) := by
  induction n with
  | zero => exact depicts t _
  | succ n h =>
    simp only [block]
    exact h.sup t (depicts t _)

theorem depicts_lasting (S : ℕ → Value (Cond P X)) :
    Depicts (lasting S) (fun G => lasting (fun k => val t (S k) G)) :=
  Depicts.all (fun m => Depicts.some t (depicts_block t S m))

theorem attained (h : ∀ k, Prior D α (S k)) (l : ∀ k, Best t D E N p (S k) (cost k)) :
    Best t D E N p (lasting S) 0 := by
  intro w o
  have b (m n : ℕ) : ∀ᶠ G in generic p,
      charge N (val t E G) (block (fun k => val t (S k) G) m n ⊓ val t (S (m+n+1)) G) ≤
        charge N (val t E G) (val t (S (m+n+1)) G) + cost (m+n+1) := by
    have d := (depicts_block t S m n).inf (depicts t (S (m+n+1)))
    have y := l (m+n+1) _ (((Prior.control h m n).inf (h (m+n+1))).full)
    filter_upwards [y,d.eq t (depicts t _) p] with G a e
    rw [e]
    exact a
  filter_upwards [eventually_countable_forall.mpr fun k => l k w o,
    eventually_countable_forall.mpr fun m => eventually_countable_forall.mpr (b m),
    (depicts t _).eq t (depicts_lasting t S) p] with G a y u
  rw [add_zero,u]
  exact optimal a y

end
end PaperII.HighRandom
