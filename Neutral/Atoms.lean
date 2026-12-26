import Neutral.Width
/-! Extracting a countable list of measurable candidate outputs without
conditioning the entire distribution of a column. -/
namespace Neutral.Probability
open MeasureTheory Moore Set
open scoped Classical ENNReal
noncomputable section
variable {Ω J : Type*} {H G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} {N : ℕ} {E : Set Ω}

def BitMeas (G : MeasurableSpace Ω) (X : Ω → Word) : Prop :=
  ∀ k, MeasurableSet[G] {x | X x k = true}

omit m in
theorem BitMeas.cylinders {X : Ω → Word} (h : BitMeas G X) (s : Piece) :
    MeasurableSet[G] (X ⁻¹' cyl s) := by
  have eq : X ⁻¹' cyl s = ⋂ i : Fin s.1, {x | s.2 i = X x i.val} := by
    ext x; simp [cyl,Agrees]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  cases s.2 i
  · convert (h i.val).compl using 1
    ext x; simp
  · convert h i.val using 1
    ext x; simp

omit m in
theorem BitMeas.pieces {X : Ω → Word} (h : BitMeas G X) (n : ℕ) (s : Piece) :
    MeasurableSet[G] {x | ListStep.piece (X x) n = s} := by
  by_cases e : n = s.1
  · obtain ⟨k,w⟩ := s
    change n = k at e
    subst k
    convert h.cylinders ⟨n,w⟩ using 1
    ext x
    simp [ListStep.piece,cyl,Agrees,funext_iff,eq_comm]
  have eq : {x | ListStep.piece (X x) n = s} = ∅ :=
    eq_empty_of_forall_notMem fun _ a => e (congrArg Sigma.fst a)
  rw [eq]; exact MeasurableSet.empty

omit m in
theorem lookup_meas [Countable J] (a : ℕ → Ω → J) (Y : J → Piece → Set Ω)
    (ha : ∀ n j, MeasurableSet[G] {x | a n x = j})
    (hy : ∀ i s, MeasurableSet[G] (Y i s)) (t : Piece) :
    BitMeas G (fun x => lookup (alive a Y x) t) := by
  intro n
  let P := {s : Piece | Extends s t ∧ n < s.1 ∧ pad s n = true}
  have eq : {x | lookup (alive a Y x) t n = true} =
      ⋃ s ∈ P, (fail a (fun j => Y j s))ᶜ := by
    ext x
    simp [lookup,alive,fail_iff,P,and_comm]
  rw [eq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    (fail_meas ha (fun j => hy j s)).compl

theorem atom_list [Countable J] [IsFiniteMeasure μ] (hm : H ≤ m) (gh : G ≤ H)
    (W : J → Ω → Word) (a : ℕ → Ω → J) (X : Ω → Word)
    (hw : ∀ j, BitMeas m (W j)) (ha : ∀ n j, MeasurableSet[G] {x | a n x = j})
    (hx : BitMeas H X)
    (T : ∀ (N : ℕ) j s, Threshold H μ N (W j ⁻¹' cyl s))
    (before : ∀ N j s, MeasurableSet[G] (T N j s).yes)
    (hit : ∀ k, ∀ x ∈ E, Eventually (fun n => Agrees (ListStep.piece (X x) k) (W (a n x) x))) :
    ∃ F : ℕ × Piece → Ω → Word, (∀ i, BitMeas G (F i)) ∧
      ∀ᵐ x ∂μ, x ∈ E → ∃ i, F i x = X x := by
  let Y (N) (j) (s) := (T N j s).yes
  let F (i : ℕ × Piece) (x : Ω) := lookup (alive a (Y i.1) x) i.2
  refine ⟨F,fun i => lookup_meas a (Y i.1) ha (before i.1) i.2,?_⟩
  let b (k n) (x : Ω) := (a n x,ListStep.piece (X x) k)
  have hb (k n) (i : J × Piece) : MeasurableSet[H] {x | b k n x = i} := by
    obtain ⟨j,s⟩ := i
    have eq : {x | b k n x = (j,s)} =
        {x | a n x = j} ∩ {x | ListStep.piece (X x) k = s} := by ext; simp [b]
    rw [eq]; exact (gh _ (ha _ _)).inter (hx.pieces _ _)
  let B (i : J × Piece) := W i.1 ⁻¹' cyl i.2
  have ev := eventual_tests (μ := μ) (E := E) (B := B) hm
    (fun N i => T N i.1 i.2) b hb hit
  have wid : ∀ᵐ x ∂μ, ∀ N j, Width N {s | x ∈ Y N j s} :=
    ae_all_iff.mpr fun N => ae_all_iff.mpr fun j =>
      word_width hm (W j) (hw j).cylinders (T N j)
  filter_upwards [ev,wid] with x good small
  intro h
  obtain ⟨N,l⟩ := good h
  obtain ⟨t,eq⟩ := extract (x := X x) (width_alive (Y := Y N) a (small N)) l
  exact ⟨(N,t),eq⟩

end
end Neutral.Probability
