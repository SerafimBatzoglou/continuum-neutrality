import Neutral.MatrixCost
/-! Convert finite error estimates to a name for a specializing
function. No hypothesis about the branch set is needed in this step. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}
open Moore.Branches
variable {lab : X ↪ Level}
variable {f : ℕ → X → ℕ}

def conflict (T : NamedTree (Condition μ) X) (lab : X ↪ Level)
    (f : ℕ → X → ℕ) (n) (y) :=
  ⋃ x : earlier lab f n y, area T x.val y ∪ area T y x.val

theorem small_earlier (lab : X ↪ Level) (f : ℕ → X → ℕ) (n y) :
    Countable (earlier lab f n y) :=
  ((initial_countable (lab y)).preimage lab.injective).mono
    (show earlier lab f n y ⊆ _ from fun _ h => h.1) |>.to_subtype

theorem conflict_bound (h : Cheap (cost T) lab f) (n y) :
    μ.real (conflict T lab f n y) ≤ budget n := by
  have := small_earlier lab f n y
  by_contra! b
  let A (i : earlier lab f n y) := area T i.val y ∪ area T y i.val
  obtain ⟨d,m⟩ := finite_approx A _ b
  exact (h n y d).not_ge
    ((m.trans_le ((measureReal_biUnion_finset_le d A).trans (Finset.sum_le_sum
      (fun i _ => measureReal_union_le _ _)))).le)

def clearAt (T : NamedTree (Condition μ) X) (lab : X ↪ Level)
    (f : ℕ → X → ℕ) (p : Condition μ) (y : X) (n : ℕ) :=
  p.val ≤ᵐ[μ] (conflict T lab f n y)ᶜ

theorem clearAt.down {n} (h : clearAt T lab f p y n) (l : q ≤ p) :
    clearAt T lab f q y n :=
  h.mono fun _ e m => e ((show q.val ⊆ p.val from l) m)

theorem clearAt.separate {n} (h : clearAt T lab f p y n) (l : lab x < lab y)
    (e : f n x = f n y) (v : Edge T p x y ∨ Edge T p y x) : False := by
  have a : p.val ≤ᵐ[μ] (area T x y ∪ area T y x) := by
    rcases v with v|v
    · exact v.area.mono fun _ g m => .inl (g m)
    exact v.area.mono fun _ g m => .inr (g m)
  apply p.no_null
  filter_upwards [a,h] with w u t
  exact fun m => t m (mem_iUnion.mpr ⟨⟨x,l,e⟩,u m⟩)

def choiceAt (T : NamedTree (Condition μ) X) (lab : X ↪ Level)
    (f : ℕ → X → ℕ) (p : Condition μ) (y : X) (k : ℕ) :=
  ∃ n, clearAt T lab f p y n ∧
    (∀ i < n, ∀ q ≤ p, ¬clearAt T lab f q y i) ∧ k = Nat.pair n (f n y)

theorem choices (h : Cheap (cost T) lab f) (p : Condition μ) (y : X) :
    ∃ q ≤ p, ∃ k, choiceAt T lab f q y k := by
  have hit : ∃ n, ∃ q ≤ p, clearAt T lab f q y n := by
    obtain ⟨n,l⟩ := exists_nat_one_div_lt p.real_pos
    have := small_earlier lab f n y
    have m : MeasurableSet (conflict T lab f n y) :=
      MeasurableSet.iUnion fun i => (area_rep T i.val y).1.union (area_rep T y i.val).1
    have k : μ (p.val \ conflict T lab f n y) ≠ 0 := by
      intro z
      have e := measure_mono_ae (ae_subset.mpr z)
      exact l.not_ge ((ENNReal.toReal_mono (measure_ne_top _ _) e).trans (conflict_bound h n y))
    exact ⟨n,⟨_,p.meas.diff m,k⟩,sdiff_subset,Eventually.of_forall fun _ t => t.2⟩
  obtain ⟨q,l,a⟩ := Nat.find_spec hit
  exact ⟨q,l,_,_,a,fun i b r k t => Nat.find_min hit b ⟨r,k.trans l,t⟩,rfl⟩

open Moore.PhiTree
variable {S : Input (Condition μ)} {L : Listing (Condition μ)}
    {u : TreeLaw S} {e : Node ↪ Level} {g : ℕ → Node → ℕ}

theorem colors (h : Cheap (cost (residual u L)) e g) :
    Coloring S L (choiceAt (residual u L) e g) where
  dense := choices h
  down := by
    rintro p q x n l ⟨i,a,b,rfl⟩
    exact ⟨i,a.down l,fun j k r m => b _ k _ (m.trans l),rfl⟩
  unique := by
    rintro p x n m ⟨i,a,b,rfl⟩ ⟨j,c,d,rfl⟩
    rcases lt_trichotomy i j with l|rfl|l
    · exact (d _ l p le_rfl a).elim
    · rfl
    exact (b _ l p le_rfl c).elim
  separates := by
    rintro p x y n s t r ⟨i,a,_,rfl⟩ ⟨j,b,_,k⟩
    obtain ⟨rfl,f⟩ := Nat.pair_eq_pair.mp k
    rcases lt_trichotomy (e x) (e y) with l|l|l
    · exact (b.separate l f (.inl ⟨s,t,r⟩)).elim
    · exact e.injective l
    exact (a.separate l f.symm (.inr ⟨s,t,r⟩)).elim

end
end Neutral.Random
