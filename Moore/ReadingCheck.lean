import Moore.WordCheck

/-!
# The existential certificate for a reading

Every quantifier of Verify ranges over c, the first uncountable ordinal,
or ω. The certificate's function fields stand for total single-valued
graphs, indexed by fixed finite-arity products. The equivalence holds for
arbitrary totalized ladder tables, including off-domain values.
-/
namespace Moore.Reading.Check

open Set Ordinal
open scoped Classical

structure Certificate (c : O) where
  node : I → Set c.ToType
  data : I → Chart c
  word : I → ℕ → Bool
  enumeration : I → ℕ → I
  scan : I → I → ℕ → ℕ → ℕ

/-- The conditions at one limit index. The single numbering function used
at each bit is one slice of the existentially supplied four-place function. -/
def AtLimit (P : Table) (a b : O) {c : O} (A : Set I)
    (node : I → Set c.ToType) (data : I → Chart c) (δ : I)
    (u : ℕ → Bool) (e : ℕ → I) (f : I → ℕ → ℕ → ℕ) : Prop :=
  Ladder P (data δ).mu ∧ Presentation (data δ).mu u A e ∧
    ∃ t < δ, ∀ j < δ, t < j → Passes P a b (node j) (data j) (data δ) u (f j)

structure Verify (P : Table) (a b : O) {c : O} (A : Set I) (w : Certificate c) : Prop where
  correct : ∀ i, Correct a b (w.node i) (w.data i)
  increase : ∀ i j : I, i < j → (w.data i).mu < (w.data j).mu
  mono : ∀ i j : I, i ≤ j → ∀ x : c.ToType, x ∈ w.node i → x ∈ w.node j
  cover : ∀ x : c.ToType, ∃ i : I, x ∈ w.node i
  cont : ∀ δ : I, Limit δ → ∀ x ∈ w.node δ, ∃ i < δ, x ∈ w.node i
  test : ∀ δ : I, Limit δ → AtLimit P a b A w.node w.data δ (w.word δ)
    (w.enumeration δ) (w.scan δ)

variable {a b c : O} {C : LadderTable} {A : Set I} {w : Certificate c}

theorem sound (hc : ω₁ < c) (h : Verify (table C) a b A w) : PrefixReads C a b c hc A := by
  let F : Chain c.ToType := ⟨w.node,fun i j hij _ hx => h.mono i j hij _ hx,
    fun i => (h.correct i).count,h.cover,h.cont⟩
  refine ⟨F,fun i => (h.correct i).initial,?_,?_⟩
  · intro i j hij
    exact (h.correct i).mu.length.trans_lt
      ((show (w.data i).mu.toOrd.val < (w.data j).mu.toOrd.val from
        ToType.mk.symm.strictMono (h.increase i j hij)).trans_eq (h.correct j).mu.length.symm)
  intro δ hδ
  obtain ⟨hl,hp,t,ht,hf⟩ := h.test δ hδ
  refine ⟨?_,w.word δ,(present_iff (h.correct δ)).mp ⟨_,hp⟩,t,ht,?_⟩
  · change LadderAt C (otp (w.node δ) ω₁)
    rw [(h.correct δ).mu.length]
    exact ladder_iff.mp hl
  intro j hj htj
  exact (passes_iff (hc := hc) (F.mono hj.le) (h.correct j) (h.correct δ)).mp
    ⟨_,hf j hj htj⟩

theorem complete (hc : ω₁ < c) (h : PrefixReads C a b c hc A) :
    ∃ w : Certificate c, Verify (table C) a b A w := by
  obtain ⟨F,hF,hinc,hr⟩ := h
  let data (i : I) := chart a b (F.node i)
  have ok (i) : Correct a b (F.node i) (data i) := chart_ok a b (F.count i) (hF i)
  have step (δ : I) : ∃ u e f, Limit δ → AtLimit (table C) a b A F.node data δ u e f := by
    by_cases hδ : Limit δ
    · obtain ⟨hl,u,hp,t,ht,hpass⟩ := hr δ hδ
      obtain ⟨e,he⟩ := (present_iff (ok δ)).mpr hp
      have ex (j : I) :
          ∃ g, j < δ → t < j → Passes (table C) a b (F.node j) (data j) (data δ) u g := by
        by_cases hj : j < δ ∧ t < j
        · obtain ⟨g,hg⟩ := (passes_iff (C := C) (hc := hc) (u := u)
            (F.mono hj.1.le) (ok j) (ok δ)).mpr (hpass j hj.1 hj.2)
          exact ⟨g,fun _ _ => hg⟩
        · exact ⟨fun _ _ => 0,fun h₁ h₂ => (hj ⟨h₁,h₂⟩).elim⟩
      choose f hf using ex
      rw [(ok δ).mu.length] at hl
      exact ⟨u,e,f,fun _ => ⟨ladder_iff.mpr hl,he,t,ht,hf⟩⟩
    · exact ⟨fun _ => false,fun _ => δ,fun _ _ _ => 0,fun h => (hδ h).elim⟩
  choose word enum scan he using step
  refine ⟨⟨F.node,data,word,enum,scan⟩,ok,?_,fun _ _ hij _ hx => F.mono hij hx,
    F.cover,F.cont,he⟩
  intro i j hij
  have ht : otp (F.node i) ω₁ < otp (F.node j) ω₁ := hinc hij
  rw [(ok i).mu.length,(ok j).mu.length] at ht
  exact ToType.mk.symm.lt_iff_lt.mp ht

theorem prefix_iff_verify (hc : ω₁ < c) :
    PrefixReads C a b c hc A ↔ ∃ w : Certificate c, Verify (table C) a b A w :=
  ⟨complete hc,fun ⟨_,h⟩ => sound hc h⟩

end Moore.Reading.Check
