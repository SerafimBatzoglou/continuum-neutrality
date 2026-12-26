import Neutral.Eventual
import Neutral.Lists
/-! A common probability threshold allows at most N pairwise
incompatible words. Thus each surviving path has an isolating prefix. -/
namespace Neutral.Probability
open MeasureTheory Set Moore
open scoped Classical ENNReal
noncomputable section
variable {Ω J : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {N : ℕ}

theorem point_width [IsFiniteMeasure μ] [Countable J] (hm : H ≤ m)
    {B : J → Set Ω} (meas : ∀ j, MeasurableSet (B j))
    (T : ∀ j, Threshold H μ N (B j)) :
    ∀ᵐ x ∂μ, ∀ F : Finset J, (↑F : Set J).PairwiseDisjoint B →
      (∀ i ∈ F, x ∈ (T i).yes) → F.card ≤ N := by
  rw [ae_all_iff]
  intro F
  by_cases h : (↑F : Set J).PairwiseDisjoint B
  · let U := ⋂ i ∈ F, (T i).yes
    have u : MeasurableSet[H] U :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (T i).meas
    by_cases ne : μ U = 0
    · rw [ae_iff]
      exact measure_mono_null (fun x a => mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
        (not_imp.mp (not_imp.mp a).2).1 i hi) ne
    have dis : (↑F : Set J).PairwiseDisjoint (fun i => U ∩ B i) := by
      intro i hi j hj e
      exact Disjoint.mono inter_subset_right inter_subset_right (h hi hj e)
    have fs : (F.card : ℝ≥0∞) * μ U ≤ (N : ℝ≥0∞) * μ U := by
      calc
        _ = ∑ _i ∈ F, μ U := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ F, (N : ℝ≥0∞) * μ (U ∩ B i) := by
          exact Finset.sum_le_sum fun i hi => (T i).high U u fun _ hx =>
            mem_iInter.mp (mem_iInter.mp hx i) hi
        _ = (N : ℝ≥0∞) * μ (⋃ i ∈ F, U ∩ B i) := by
          rw [measure_biUnion_finset dis (fun j _ => (hm _ u).inter (meas j)),Finset.mul_sum]
        _ ≤ _ := mul_le_mul_right (measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)) _
    have z := (ENNReal.mul_le_mul_iff_left ne (measure_ne_top μ U)).mp fs
    exact Filter.Eventually.of_forall (fun _ _ _ => by exact_mod_cast z)
  exact Filter.Eventually.of_forall (fun _ b => (h b).elim)

def cyl (s : Piece) : Set Word := {x | Agrees s x}
def Width (N : ℕ) (A : Set Piece) :=
  ∀ F : Finset Piece, (↑F : Set Piece).PairwiseDisjoint cyl →
    (∀ s ∈ F, s ∈ A) → F.card ≤ N

def alive (a : ℕ → Ω → J) (Y : J → Piece → Set Ω) (x : Ω) : Set Piece :=
  {s | Eventually (fun n => x ∈ Y (a n x) s)}

omit m in
theorem width_alive (a : ℕ → Ω → J) {Y : J → Piece → Set Ω} {x : Ω}
    (h : ∀ j, Width N {s | x ∈ Y j s}) : Width N (alive a Y x) := by
  intro F dis hs
  have ev : ∀ᶠ n in Filter.atTop, ∀ s ∈ F, x ∈ Y (a n x) s :=
    (F.eventually_all).mpr (fun s b => Filter.eventually_atTop.mpr (hs s b))
  obtain ⟨n,k⟩ := ev.exists
  exact h (a n x) F dis k

def pad (s : Piece) : Word := fun n => if h : n < s.1 then s.2 ⟨n,h⟩ else false

theorem pad_agrees (s : Piece) : Agrees s (pad s) := by
  intro i
  simp [pad,i.isLt]

theorem word_width [IsFiniteMeasure μ] (hm : H ≤ m) (W : Ω → Word)
    (meas : ∀ s, MeasurableSet (W ⁻¹' cyl s)) (T : ∀ s, Threshold H μ N (W ⁻¹' cyl s)) :
    ∀ᵐ x ∂μ, Width N {s | x ∈ (T s).yes} := by
  filter_upwards [point_width hm meas T] with x hx
  intro F d
  refine hx F ?_
  intro s hs t ht n
  exact disjoint_left.mpr (fun _ u v => disjoint_left.mp (d hs ht n) u v)

def Extends (s t : Piece) : Prop :=
  t.1 ≤ s.1 ∧ ∀ i : Fin t.1, pad s i.val = t.2 i

def lookup (A : Set Piece) (t : Piece) : Word := fun n =>
  decide (∃ s ∈ A, Extends s t ∧ n < s.1 ∧ pad s n = true)

theorem agrees_pad {x : Word} {s : Piece} (h : Agrees s x) {i : ℕ} (l : i < s.1) :
    pad s i = x i := (pad_agrees s ⟨i,l⟩).symm.trans (h ⟨i,l⟩)

theorem isolate {x : Word} {A : Set Piece} (small : Width N A) :
    ∃ k : ℕ, ∀ s ∈ A, Extends s (ListStep.piece x k) → Agrees s x := by
  by_contra! bad
  have many (n : ℕ) : ∃ F : Finset Piece, F.card = n ∧ (↑F : Set Piece).PairwiseDisjoint cyl ∧
      ∀ t ∈ F, t ∈ A ∧ ¬Agrees t x := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨F,e,d,b⟩ := ih
      obtain ⟨k,hk⟩ := (F.finite_toSet.image (fun t => t.1)).bddAbove
      obtain ⟨s,ms,ext,u⟩ := bad k
      have sep (t) (mt : t ∈ F) : Disjoint (cyl s) (cyl t) := by
        have lt : t.1 ≤ k := hk ⟨t,mt,rfl⟩
        apply disjoint_left.mpr
        intro y a r
        apply (b t mt).2
        intro i
        have low := i.isLt.trans_le lt
        exact (r i).trans ((agrees_pad a (low.trans_le ext.1)).symm.trans (ext.2 ⟨i,low⟩))
      have notin : s ∉ F := fun m => disjoint_left.mp (sep s m) (pad_agrees s) (pad_agrees s)
      refine ⟨insert s F,by rw [Finset.card_insert_of_notMem notin,e],?_,?_⟩
      · intro a ha c hc ne
        rcases Finset.mem_insert.mp ha with rfl|ma <;> rcases Finset.mem_insert.mp hc with rfl|mc
        · exact (ne rfl).elim
        · exact sep c mc
        · exact (sep a ma).symm
        · exact d ma mc ne
      intro t mt
      rcases Finset.mem_insert.mp mt with rfl|m
      · exact ⟨ms,u⟩
      exact b t m
  obtain ⟨F,e,d,b⟩ := many (N+1)
  exact (Nat.not_succ_le_self N) (e.ge.trans (small F d (fun t h => (b t h).1)))

theorem extract {x : Word} {A : Set Piece} (small : Width N A)
    (all : ∀ k, ListStep.piece x k ∈ A) : ∃ t, lookup A t = x := by
  obtain ⟨k,b⟩ := isolate (x := x) small
  refine ⟨ListStep.piece x k,?_⟩
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [lookup,decide_eq_true_eq]
  constructor
  · rintro ⟨s,a,e,l,h⟩; exact (agrees_pad (b _ a e) l).symm.trans h
  intro h
  let m := max k (n+1)
  have ag : Agrees (ListStep.piece x m) x := fun _ => rfl
  have l : k ≤ m := le_max_left ..
  have r : n < m := (Nat.lt_succ_self n).trans_le (le_max_right ..)
  exact ⟨_,all m,⟨l,fun i => agrees_pad ag (i.isLt.trans_le l)⟩,r,(agrees_pad ag r).trans h⟩

end
end Neutral.Probability
