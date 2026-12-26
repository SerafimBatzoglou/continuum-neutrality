import PaperII.ACodeBase

/-! # Graph certificates for the reversed reading

The bit graph is indexed by the μ-projection d rather than the filtration
index δ. A single stream therefore supplies both the prefix tests and
the presentations, even at ordinals not reached by the filtration.
-/
namespace Neutral.ACode
open Moore Moore.Reading Moore.Reading.Check Moore.Bounded Ordinal Set
open scoped Classical
noncomputable section

variable {a b c : O} {C : LadderTable} {P : Table} {u : Stream}

def Output (R : Graphs c) (δ j d : I) (k : ℕ) (x y z : Set ℕ) : Prop :=
  ∃ s p q, (s = 0 ∨ s - 1 ∈ x) ∧ First x y s p ∧ First x z s q ∧
    ((∀ i < k, ∀ v, R.scan δ j k i v → s < v ∧ Scan.Occupied x y z v) ∧
    (∀ i < k, ∀ i' < k, ∀ v, R.scan δ j k i' v → R.scan δ j k i v → i = i') ∧
    ∀ v > s, Scan.Occupied x y z v → ∃ i < k, R.scan δ j k i v) ∧
    (q < p ↔ R.bit d k)

def Compare (R : Graphs c) (P : Table) (a b : O) (δ j : I) : Prop :=
  ∃ d i u v w, R.mu δ d ∧ R.mu j i ∧ R.first δ u ∧ R.second δ v ∧ R.last δ w ∧
    ∃ n, Height P d i n ∧ ∀ k < n, Output R δ j d k (R.Heights P δ j a u 0)
      (R.Heights P δ j b v 0) (R.Heights P δ j c w 0)

def Valid (R : Graphs c) (P : Table) (a b : O) : Prop :=
  Rows.filtration a b R ∧ Extra a b R.node ∧
  ∀ δ, Limit δ → ∃ d, R.mu δ d ∧ Ladder P d ∧
    ∃ t < δ, ∀ j < δ, t < j → Compare R P a b δ j

def data (R : Graphs c) : Stream := fun d k => decide (R.bit d k)

theorem data_encode (w : Certificate c) : data (Graphs.encode w) = w.word := by
  funext d k
  rw [Bool.eq_iff_iff, data, decide_eq_true_eq]
  rfl

theorem output_iff (w : Certificate c) (δ j d : I) (k : ℕ) (x y z : Set ℕ) :
    Output (Graphs.encode w) δ j d k x y z ↔ RevBit x y z k (w.word d k) (w.scan δ j k) := by
  simp [Output,RevBit,Numbered,Graphs.encode]

theorem compare_iff (w : Certificate c) (δ j : I)
    (sub : w.node j ⊆ w.node δ) (h : Correct a b (w.node δ) (w.data δ))
    (l : Correct a b (w.node j) (w.data j)) :
    Compare (Graphs.encode w) (table C) a b δ j ↔
    ∀ k < height (C (otp (w.node δ) ω₁)) (otp (w.node j) ω₁),
      RevBit (imageHeights C (w.node j) (w.node δ) a 0)
        (imageHeights C (w.node j) (w.node δ) b 0)
        (imageHeights C (w.node j) (w.node δ) c 0) k
        (w.word (cut (w.node δ)) k) (w.scan δ j k) := by
  have eq : cut (w.node δ) = (w.data δ).mu := by
    apply ToType.mk.symm.injective
    exact Subtype.ext ((cut_val h.initial).trans h.mu.length)
  simp only [Compare,output_iff,Graphs.heights_eq,height_iff,eq,h.mu.length,l.mu.length]
  simp [Graphs.encode,attained_eq sub h.first,attained_eq sub h.second,attained_eq sub h.last]

structure Verify (C : LadderTable) (a b : O) (w : Certificate c) : Prop where
  correct : ∀ i, Correct a b (w.node i) (w.data i)
  increase : ∀ i j : I, i < j → (w.data i).mu < (w.data j).mu
  mono : ∀ i j : I, i ≤ j → ∀ x : c.ToType, x ∈ w.node i → x ∈ w.node j
  cover : ∀ x : c.ToType, ∃ i : I, x ∈ w.node i
  cont : ∀ δ : I, Limit δ → ∀ x ∈ w.node δ, ∃ i < δ, x ∈ w.node i
  extra : Extra a b w.node
  test : ∀ δ, Limit δ → Ladder (table C) (w.data δ).mu ∧
    ∃ t < δ, ∀ j < δ, t < j → Compare (Graphs.encode w) (table C) a b δ j

theorem valid_iff (w : Certificate c) :
    Valid (Graphs.encode w) (table C) a b ↔ Verify C a b w := by
  simp only [Valid,Rows.filtration,Graphs.encode_wf,Graphs.row_iff,true_and]
  simp [Graphs.encode]
  constructor
  · rintro ⟨⟨h,h1,h2,h3,h4⟩,h5,h6⟩
    exact ⟨h,h1,h2,h3,h4,h5,h6⟩
  · exact fun h => ⟨⟨h.correct,h.increase,h.mono,h.cover,h.cont⟩,h.extra,h.test⟩

theorem sound {w : Certificate c} (cuts : ω₁ < a ∧ a < b ∧ b < c) (h : Verify C a b w) :
    ∃ F : Chain c.ToType, F.node = w.node ∧ Reads C a b c F w.word := by
  let F : Chain c.ToType := ⟨w.node,fun i j hij _ hx => h.mono i j hij _ hx,
    fun i => (h.correct i).count,h.cover,h.cont⟩
  refine ⟨F,rfl,⟨⟨cuts,fun i => (h.correct i).initial,?_,h.extra⟩,?_⟩⟩
  · intro i j hij
    exact (h.correct i).mu.length.trans_lt
      ((show (w.data i).mu.toOrd.val < (w.data j).mu.toOrd.val from
        ToType.mk.symm.strictMono (h.increase i j hij)).trans_eq (h.correct j).mu.length.symm)
  intro δ hδ
  obtain ⟨hl,t,ht,hf⟩ := h.test δ hδ
  refine ⟨?_,t,ht,?_⟩
  · change LadderAt C (otp (w.node δ) ω₁)
    rw [(h.correct δ).mu.length]
    exact ladder_iff.mp hl
  intro j hj htj k hk
  exact ⟨_,(compare_iff w δ j (F.mono hj.le) (h.correct δ) (h.correct j)).mp
    (hf j hj htj) k hk⟩

theorem complete {F : Chain c.ToType} (h : Reads C a b c F u) :
    ∃ R : Graphs c, R.node = F.node ∧ data R = u ∧ Valid R (table C) a b := by
  let D (i : I) := chart a b (F.node i)
  have ok (i) : Correct a b (F.node i) (D i) := chart_ok a b (F.count i) (h.init i)
  let bit (δ j : I) (k : ℕ) :=
    RevBit (imageHeights C (F.node j) (F.node δ) a 0)
      (imageHeights C (F.node j) (F.node δ) b 0)
      (imageHeights C (F.node j) (F.node δ) c 0) k (u (cut (F.node δ)) k)
  have step (δ j : I) (k : ℕ) : ∃ f, (∃ g, bit δ j k g) → bit δ j k f := by
    by_cases hh : ∃ g, bit δ j k g
    · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    · exact ⟨fun _ => 0,fun he => (hh he).elim⟩
  choose scan he using step
  let w : Certificate c := ⟨F.node,D,u,fun i _ => i,scan⟩
  refine ⟨Graphs.encode w,rfl,data_encode w,(valid_iff w).mpr
    ⟨ok,?_,fun _ _ hij _ hx => F.mono hij hx,F.cover,F.cont,h.extra,?_⟩⟩
  · intro i j hij
    have ht : otp (F.node i) ω₁ < otp (F.node j) ω₁ := h.inc hij
    rw [(ok i).mu.length,(ok j).mu.length] at ht
    exact ToType.mk.symm.lt_iff_lt.mp ht
  intro δ hδ
  obtain ⟨hl,t,ht,hp⟩ := h.test δ hδ
  rw [(ok δ).mu.length] at hl
  refine ⟨ladder_iff.mpr hl,t,ht,?_⟩
  intro j hj htj
  apply (compare_iff w δ j (F.mono hj.le) (ok δ) (ok j)).mpr
  exact fun k hk => he δ j k (hp j hj htj k hk)

theorem Valid.reads {R : Graphs c} (h : Valid R (table C) a b)
    (cuts : ω₁ < a ∧ a < b ∧ b < c) :
    ∃ F : Chain c.ToType, F.node = R.node ∧ Reads C a b c F (data R) := by
  obtain ⟨w,rfl⟩ := Graphs.exists_encode h.1.1
  rw [data_encode]
  exact sound cuts ((valid_iff w).mp h)

end
end Neutral.ACode
