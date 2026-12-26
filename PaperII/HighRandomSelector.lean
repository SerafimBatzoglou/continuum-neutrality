import PaperII.HighRandomList

/-! # A countable list for a column in the named extension -/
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

open Probability

theorem list_column [Countable J]
    (a : ℕ → JointPoint P X → J) (W : J → JointPoint P X → Word)
    (Z : JointPoint P X → Word)
    (ha : ∀ n j, MeasurableSet[earlier t p D α] {x | a n x = j})
    (hz : BitMeas (earlier t p D univ) Z)
    (T : J → Piece → Value (Cond P X)) (hw : ∀ j s, Draw t p (T j s) (W j ⁻¹' cyl s))
    (best : ∀ (N : ℕ) j s, ∃ v, Prior D α v ∧ Best t D (T j s) N p v 0) :
    ∃ F : ℕ × Piece → JointPoint P X → Word,
      (∀ i, BitMeas (earlier t p D α) (F i)) ∧
      ∀ᶠ G in generic p, ∀ᵐ x ∂Random.cube X,
        Hit a W Z (G,x) → ∃ i, F i (G,x) = Z (G,x) := by
  choose V v h using best
  let Y N j s := spot t (V N j s)
  let F (i : ℕ × Piece) (x : JointPoint P X) := lookup (alive a (Y i.1) x) i.2
  have ym (N j s) : MeasurableSet[earlier t p D α] (Y N j s) := prior_spot t (v N j s)
  let C := range (fun b : ℕ × J => {x | a b.1 x = b.2}) ∪
    range (fun k => {x | Z x k = true}) ∪ range (fun r : ℕ × J × Piece => Y r.1 r.2.1 r.2.2)
  have c : C.Countable := ((countable_range _).union (countable_range _)).union (countable_range _)
  have u : earlier t p D α ≤ earlier t p D univ := earlier_mono t (subset_univ α)
  have g : ∀ A ∈ C, MeasurableSet[earlier t p D univ] A := by
    rintro A ((⟨r,rfl⟩|⟨k,rfl⟩)|⟨r,rfl⟩)
    · exact u _ (ha _ _)
    · exact hz k
    exact u _ (ym _ _ _)
  refine ⟨F,fun i => lookup_meas a (Y i.1) ha (ym i.1) i.2,?_⟩
  have cut (N j s) := hahn t c g (hw j s) (drawn t (V N j s) p)
    (.inr ⟨(N,j,s),rfl⟩) (h N j s)
  filter_upwards [space_le t c g,
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr (hw j),
    eventually_countable_forall.mpr fun N => eventually_countable_forall.mpr fun j =>
      eventually_countable_forall.mpr (cut N j)] with G l y z
  choose H b using z
  have e := outputs (Random.cube X) l
    (fun n x => a n (G,x)) (fun j x => W j (G,x)) (fun x => Z (G,x))
    (fun n j => fibre_mem G (C := C) (.inl (.inl ⟨(n,j),rfl⟩)))
    (fun k => fibre_mem G (C := C) (.inl (.inr ⟨k,rfl⟩)))
    (fun j s => (y j s).1) H
  simp only [b] at e
  exact e

variable {u : Cond P X}

theorem choose_list [Countable J] (V : ℕ → Value (Cond P X)) (Z : JointPoint P X → Word)
    (z : ∀ k, Draw t u.stem (V k) {x | Z x k = true})
    (F : J → JointPoint P X → Word) (g : ∀ j, BitMeas (earlier t u.stem D α) (F j))
    (l : Holds u (fun x => ∃ j, F j x = Z x)) :
    ∃ b ≤ u, ∃ R : ℕ → Value (Cond P X),
      (∀ k, Prior D α (R k)) ∧ ∀ k, PsiBool.Stable b (R k) (V k) := by
  choose R h r using fun j k => draw_prior t (g j k)
  have e (j) : Draw t u.stem (⨅ k, agree (R j k) (V k)) {x | F j x = Z x} := by
    have eq : {x | F j x = Z x} =
        ⋂ k, {x | x ∈ {x | F j x k = true} ↔ x ∈ {x | Z x k = true}} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, ← Bool.eq_iff_iff,funext_iff]
    rw [eq]
    exact Draw.all fun k => (r j k).agree (z k)
  have y : (⨆ j, ⨅ k, agree (R j k) (V k)).atCond u :=
    (Draw.some e).at_iff.mpr (by simpa only [mem_iUnion,mem_ofPred_eq] using l)
  obtain ⟨b,i,j,o⟩ := (Value.some_at ..).mp y u le_rfl
  refine ⟨b,i,R j,h j,fun k q m => ?_⟩
  have d := (Value.all_at ..).mp o k
  exact ⟨(Value.imp_at ..).mp d.1 q m,(Value.imp_at ..).mp d.2 q m⟩

theorem respond (prop : PhiTree.Proper P)
    (W : I → ℕ → JointPoint P X → Moore.Word)
    (K : I → ℕ → Piece → Value (Cond P X))
    (k : ∀ i j s, Draw t u.stem (K i j s) (W i j ⁻¹' Probability.cyl s))
    (a : ∀ δ, AtLimit δ →
      ∃ (a : ℕ → JointPoint P X → Iio δ) (Z : JointPoint P X → Moore.Word),
        (∀ k i, MeasurableSet[earlier t u.stem D (Iio δ)] {x | a k x = i}) ∧
        (∀ k : ℕ, Draw t u.stem (cell D 6 (lv δ) k) {x | Z x k = true}) ∧
        Holds u (fun x => ∃ j, Hit a (fun i => W i.val j) Z x)) :
    ∃ b ≤ u, ∃ δ, AtLimit δ ∧ ∃ F : ℕ → Value (Cond P X),
      (∀ k, Prior D (Iio δ) (F k)) ∧
      ∀ k : ℕ, PsiBool.Stable b (F k) (cell D 6 (lv δ) k) := by
  obtain ⟨q,l,δ,y,g⟩ := best_cut t prop u.stem D (fun i (r : ℕ × Piece) => K i r.1 r.2)
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  obtain ⟨L,Z,h,z,m⟩ := a δ y
  let b := u.shift l
  have e (n j) : MeasurableSet[earlier t b.stem D (Iio δ)] {x | L n x = j} := by
    obtain ⟨v,w,r⟩ := draw_prior t (h n j)
    exact ⟨v,w,r.down l⟩
  have x : BitMeas (earlier t b.stem D univ) Z := fun n =>
    ⟨_,Prior.seq (mem_univ δ) n,(z n).down l⟩
  choose F d f using fun j => list_column t L (fun i => W i.val j) Z e x (fun i => K i.val j)
    (fun i s => (k _ _ s).down l) (fun N i s => g i.val i.property (j,s) N)
  have hit : Holds b (fun x => ∃ r : ℕ × ℕ × Piece, F r.1 r.2 x = Z x) := by
    filter_upwards [Filter.Eventually.filter_mono (generic_mono l) m,
      eventually_countable_forall.mpr f] with G u w
    filter_upwards [u,ae_all_iff.mpr w] with x h i
    intro r
    obtain ⟨j,k⟩ := h r
    obtain ⟨v,g⟩ := i j k
    exact ⟨(j,v),g⟩
  obtain ⟨c,i,O,v,g⟩ := choose_list t (fun n : ℕ => cell D 6 (lv δ) n) Z
    (fun n => (z n).down l) (fun r : ℕ × ℕ × Piece => F r.1 r.2) (fun r => d _ _) hit
  exact ⟨c,i.trans (Cond.shift_le l),δ,y,O,v,g⟩

end
end PaperII.HighRandom
