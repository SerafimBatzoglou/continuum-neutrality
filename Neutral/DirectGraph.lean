import Neutral.Pred
/-! Direct-word variant of Moore.ReadingCheck and Moore.ReadingGraphs.
We reuse the chart proof and the numbering proof without the key predicate. -/
namespace Neutral.DirectGraph
open Moore Moore.Reading Moore.Reading.Check Moore.Bounded
open Ordinal Set
open scoped Classical
noncomputable section
def LimitPass (P : Table) (a b : O) {c : O} (r : Word)
    (node : I → Set c.ToType) (data : I → Chart c) (δ : I)
    (u : ℕ → Bool) (f : I → ℕ → ℕ → ℕ) : Prop :=
  Ladder P (data δ).mu ∧ u = r ∧
    ∃ t < δ, ∀ j < δ, t < j → Passes P a b (node j) (data j) (data δ) u (f j)

structure Verify (P : Table) (a b : O) {c : O} (r : Word) (w : Certificate c) : Prop where
  correct : ∀ i, Correct a b (w.node i) (w.data i)
  increase : ∀ i j : I, i < j → (w.data i).mu < (w.data j).mu
  mono : ∀ i j : I, i ≤ j → ∀ x : c.ToType, x ∈ w.node i → x ∈ w.node j
  cover : ∀ x : c.ToType, ∃ i : I, x ∈ w.node i
  cont : ∀ δ : I, Limit δ → ∀ x ∈ w.node δ, ∃ i < δ, x ∈ w.node i
  test : ∀ δ : I, Limit δ → LimitPass P a b r w.node w.data δ (w.word δ)
    (w.scan δ)

variable {a b c : O} {C : LadderTable} {r : Word} {w : Certificate c}

theorem sound (hc : ω₁ < c) (h : Verify (table C) a b r w) : DirectAt C a b c hc r := by
  let F : Chain c.ToType := ⟨w.node,fun i j hij _ hx => h.mono i j hij _ hx,
    fun i => (h.correct i).count,h.cover,h.cont⟩
  refine ⟨F,fun i => (h.correct i).initial,?_,?_⟩
  · intro i j hij
    exact (h.correct i).mu.length.trans_lt
      ((show (w.data i).mu.toOrd.val < (w.data j).mu.toOrd.val from
        ToType.mk.symm.strictMono (h.increase i j hij)).trans_eq (h.correct j).mu.length.symm)
  intro δ hδ
  obtain ⟨hl,hp,t,ht,hf⟩ := h.test δ hδ
  refine ⟨?_,t,ht,?_⟩
  · change LadderAt C (otp (w.node δ) ω₁)
    rw [(h.correct δ).mu.length]
    exact ladder_iff.mp hl
  intro j hj htj
  rw [← hp]
  exact (passes_iff (hc := hc) (F.mono hj.le) (h.correct j) (h.correct δ)).mp
    ⟨_,hf j hj htj⟩

theorem complete (hc : ω₁ < c) (h : DirectAt C a b c hc r) :
    ∃ w : Certificate c, Verify (table C) a b r w := by
  obtain ⟨F,hF,hinc,hr⟩ := h
  let data (i : I) := chart a b (F.node i)
  have ok (i) : Correct a b (F.node i) (data i) := chart_ok a b (F.count i) (hF i)
  have step (δ : I) : ∃ f, Limit δ → LimitPass (table C) a b r F.node data δ r f := by
    by_cases hδ : Limit δ
    · obtain ⟨hl,t,ht,hpass⟩ := hr δ hδ
      have ex (j : I) :
          ∃ g, j < δ → t < j → Passes (table C) a b (F.node j) (data j) (data δ) r g := by
        by_cases hj : j < δ ∧ t < j
        · obtain ⟨g,hg⟩ := (passes_iff (C := C) (hc := hc) (u := r)
            (F.mono hj.1.le) (ok j) (ok δ)).mpr (hpass j hj.1 hj.2)
          exact ⟨g,fun _ _ => hg⟩
        · exact ⟨fun _ _ => 0,fun h₁ h₂ => (hj ⟨h₁,h₂⟩).elim⟩
      choose f hf using ex
      rw [(ok δ).mu.length] at hl
      exact ⟨f,fun _ => ⟨ladder_iff.mpr hl,rfl,t,ht,hf⟩⟩
    · exact ⟨fun _ _ _ => 0,fun h => (hδ h).elim⟩
  choose scan he using step
  refine ⟨⟨F.node,data,fun _ => r,fun i _ => i,scan⟩,ok,?_,fun _ _ hij _ hx => F.mono hij hx,
    F.cover,F.cont,he⟩
  intro i j hij
  have ht : otp (F.node i) ω₁ < otp (F.node j) ω₁ := hinc hij
  rw [(ok i).mu.length,(ok j).mu.length] at ht
  exact ToType.mk.symm.lt_iff_lt.mp ht


def Valid (R : Graphs c) (P : Table) (a b : O) (r : Word) : Prop :=
  Rows.filtration a b R ∧
  ∀ δ, Limit δ → ∃ d, R.mu δ d ∧ Ladder P d ∧
    (∀ k, R.bit δ k ↔ r k = true) ∧
    ∃ t < δ, ∀ j < δ, t < j → R.Compare P a b δ j

theorem valid_iff (w : Certificate c) {P : Table} :
    Valid (Graphs.encode w) P a b r ↔ Verify P a b r w := by
  simp only [Valid,Rows.filtration,Graphs.encode_wf,Graphs.row_iff,Graphs.compare_iff,true_and]
  simp [Graphs.encode,← funext_iff]
  constructor
  · rintro ⟨⟨h,h1,h2,h3,h4⟩,h5⟩
    exact ⟨h,h1,h2,h3,h4,h5⟩
  · exact fun h => ⟨⟨h.correct,h.increase,h.mono,h.cover,h.cont⟩,h.test⟩

theorem direct_iff (hc : ω₁ < c) :
    DirectAt C a b c hc r ↔ ∃ R : Graphs c, Valid R (table C) a b r := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := complete hc h
    exact ⟨Graphs.encode w,(valid_iff w).mpr hw⟩
  · rintro ⟨R,h⟩
    obtain ⟨w,rfl⟩ := Graphs.exists_encode h.1.1
    exact sound hc ((valid_iff w).mp h)

end
end Neutral.DirectGraph
