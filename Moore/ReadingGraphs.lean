import Moore.ReadingCheck

/-!
# Eliminating function variables from the reading certificate

The graph language has only relations. A graph row is checked for existence
and uniqueness using its indicated small sorts. A word bit is represented
by the truth of a binary relation. All applications in the verification
predicate are replaced by tests against entries of the corresponding graph.
-/
namespace Moore.Reading.Check

open Set Ordinal
open scoped Classical

/-- A graph with a unique value at every argument. -/
def Total {α β : Type} (r : α → β → Prop) : Prop :=
  ∀ x, ∃ y, r x y ∧ ∀ z, r x z → z = y

theorem total_eq {α β : Type} {r : α → β → Prop} (h : Total r) :
    ∃ f : α → β, ∀ x y, r x y ↔ f x = y := by
  unfold Total at h
  choose f hf hv using h
  exact ⟨f,fun x y => ⟨fun hr => (hv x y hr).symm,fun e => e ▸ hf x⟩⟩

structure Graphs (c : O) where
  node : I → Set c.ToType
  rank : I → c.ToType → I → Prop
  mu : I → I → Prop
  first : I → I → Prop
  second : I → I → Prop
  last : I → I → Prop
  bit : I → ℕ → Prop
  enum : I → ℕ → I → Prop
  scan : I → I → ℕ → ℕ → ℕ → Prop

namespace Graphs
variable {c a b : O} {P : Table} {A : Set I}

def WellFormed (R : Graphs c) : Prop :=
  Total (fun p : I × c.ToType => R.rank p.1 p.2) ∧
  Total R.mu ∧ Total R.first ∧ Total R.second ∧ Total R.last ∧
  Total (fun p : I × ℕ => R.enum p.1 p.2) ∧
  Total (fun p : I × I × ℕ × ℕ => R.scan p.1 p.2.1 p.2.2.1 p.2.2.2)

def encode (w : Certificate c) : Graphs c where
  node := w.node
  rank i x j := (w.data i).rank x = j
  mu i j := (w.data i).mu = j
  first i j := (w.data i).first = j
  second i j := (w.data i).second = j
  last i j := (w.data i).last = j
  bit i n := w.word i n = true
  enum i n j := w.enumeration i n = j
  scan δ j k i v := w.scan δ j k i = v

theorem encode_wf (w : Certificate c) : WellFormed (encode w) := by
  simp [WellFormed,Total,encode]

theorem exists_encode {R : Graphs c} (h : R.WellFormed) : ∃ w, R = encode w := by
  obtain ⟨r,hr⟩ := total_eq h.1
  obtain ⟨m,hm⟩ := total_eq h.2.1
  obtain ⟨a,ha⟩ := total_eq h.2.2.1
  obtain ⟨b,hb⟩ := total_eq h.2.2.2.1
  obtain ⟨d,hd⟩ := total_eq h.2.2.2.2.1
  obtain ⟨e,he⟩ := total_eq h.2.2.2.2.2.1
  obtain ⟨f,hf⟩ := total_eq h.2.2.2.2.2.2
  refine ⟨⟨R.node,fun i => ⟨fun x => r (i,x),m i,a i,b i,d i⟩,
    fun i n => decide (R.bit i n),fun i n => e (i,n),fun δ j k i => f (δ,j,k,i)⟩,?_⟩
  have hr' (i x j) : R.rank i x j ↔ r (i,x) = j := hr (i,x) j
  have he' (i n j) : R.enum i n j ↔ e (i,n) = j := he (i,n) j
  have hf' (δ j k i v) : R.scan δ j k i v ↔ f (δ,j,k,i) = v := hf (δ,j,k,i) v
  cases R
  simp only [encode,decide_eq_true_eq,Graphs.mk.injEq]
  exact ⟨trivial,funext fun i => funext fun x => funext fun j => propext (hr' i x j),
    funext fun i => funext fun j => propext (hm i j),
    funext fun i => funext fun j => propext (ha i j),
    funext fun i => funext fun j => propext (hb i j),
    funext fun i => funext fun j => propext (hd i j),trivial,
    funext fun i => funext fun n => funext fun j => propext (he' i n j),
    funext fun δ => funext fun j => funext fun k => funext fun i => funext fun v =>
      propext (hf' δ j k i v)⟩

def Segment (R : Graphs c) (i : I) (k : O) (d : I) : Prop :=
  (∀ x ∈ proj (R.node i) k, ∀ p, R.rank i x p → p < d) ∧
  (∀ x ∈ proj (R.node i) k, ∀ y ∈ proj (R.node i) k,
    ∀ p q, R.rank i x p → R.rank i y q → (x < y ↔ p < q)) ∧
  ∀ j < d, ∃ x ∈ proj (R.node i) k, R.rank i x j

def Row (R : Graphs c) (a b : O) (i : I) : Prop :=
  ∃ d p q r, R.mu i d ∧ R.first i p ∧ R.second i q ∧ R.last i r ∧
    R.Segment i ω₁ d ∧ R.Segment i a p ∧ R.Segment i b q ∧ R.Segment i c r ∧
    ∀ x : c.ToType, x.toOrd.val < ω₁ → (x ∈ R.node i ↔ x.toOrd.val < d.toOrd.val)

def Pres (R : Graphs c) (A : Set I) (δ d : I) : Prop :=
  (∀ n j, R.enum δ n j → j < d) ∧
  (∀ j < d, ∃ n, R.enum δ n j) ∧
  (∀ m n j, R.enum δ n j → R.enum δ m j → m = n) ∧
  (∀ m n i j, R.enum δ m i → R.enum δ n j → (i < j ↔ R.bit δ (2 * Nat.pair m n))) ∧
  ∀ n j, R.enum δ n j → (j ∈ A ↔ R.bit δ (2 * n + 1))

def Heights (R : Graphs c) (P : Table) (δ j : I) (k : O) (d : I) (n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∃ x ∈ proj (R.node j) k, ∃ i, R.rank δ x i ∧ Height P d i m}

def Output (R : Graphs c) (δ j : I) (k : ℕ) (x y z : Set ℕ) : Prop :=
  ∃ s p q, (s = 0 ∨ s - 1 ∈ x) ∧ First x y s p ∧ First x z s q ∧
    ((∀ i < k, ∀ v, R.scan δ j k i v → v < s ∧ Scan.Occupied x y z v) ∧
    (∀ i < k, ∀ i' < k, ∀ v, R.scan δ j k i' v → R.scan δ j k i v → i = i') ∧
    ∀ v < s, Scan.Occupied x y z v → ∃ i < k, R.scan δ j k i v) ∧
    (q < p ↔ R.bit δ k)

def Compare (R : Graphs c) (P : Table) (a b : O) (δ j : I) : Prop :=
  ∃ d i u v w, R.mu δ d ∧ R.mu j i ∧ R.first δ u ∧ R.second δ v ∧ R.last δ w ∧
    ∃ n, Height P d i n ∧ ∀ k < n, R.Output δ j k (R.Heights P δ j a u n)
      (R.Heights P δ j b v n) (R.Heights P δ j c w n)

/-- The full relational test, with no quantification over functions or
sets. The parameters x,y,z to Output are bounded predicate abbreviations. -/
def Valid (R : Graphs c) (P : Table) (a b : O) (A : Set I) : Prop :=
  R.WellFormed ∧ (∀ i, R.Row a b i) ∧
  (∀ i j, i < j → ∀ p q, R.mu i p → R.mu j q → p < q) ∧
  (∀ i j, i ≤ j → ∀ x, x ∈ R.node i → x ∈ R.node j) ∧
  (∀ x, ∃ i, x ∈ R.node i) ∧
  (∀ δ, Limit δ → ∀ x, x ∈ R.node δ → ∃ i < δ, x ∈ R.node i) ∧
  ∀ δ, Limit δ → ∃ d, R.mu δ d ∧ Ladder P d ∧ R.Pres A δ d ∧
    ∃ t < δ, ∀ j < δ, t < j → R.Compare P a b δ j

variable (w : Certificate c)

theorem row_iff (i : I) :
    (encode w).Row a b i ↔ Correct a b (w.node i) (w.data i) := by
  simp [Row,Segment,encode]
  constructor
  · rintro ⟨m,f,s,l,h⟩
    exact ⟨m,f,s,l,h⟩
  · exact fun h => ⟨h.mu,h.first,h.second,h.last,h.init⟩

theorem pres_iff (δ d : I) :
    (encode w).Pres A δ d ↔ Presentation d (w.word δ) A (w.enumeration δ) := by
  simp [Pres,Presentation,encode]

theorem heights_eq (δ j : I) (k : O) (d : I) (n : ℕ) :
    (encode w).Heights P δ j k d n =
      Attained P (w.node j) k (w.data δ).rank d n := by
  ext
  simp [Heights,Attained,encode]

theorem output_iff (δ j : I) (k : ℕ) (x y z : Set ℕ) :
    (encode w).Output δ j k x y z ↔ Bit x y z k (w.word δ k) (w.scan δ j k) := by
  simp [Output,Bit,Numbering,encode]

theorem compare_iff (δ j : I) :
    (encode w).Compare P a b δ j ↔
      Passes P a b (w.node j) (w.data j) (w.data δ) (w.word δ) (w.scan δ j) := by
  simp only [Compare,Passes,At,output_iff,heights_eq]
  simp [encode]

theorem valid_iff :
    (encode w).Valid P a b A ↔ Verify P a b A w := by
  simp only [Valid,encode_wf,row_iff,pres_iff,compare_iff,true_and]
  simp [encode]
  constructor
  · rintro ⟨h,h1,h2,h3,h4,h5⟩
    exact ⟨h,h1,h2,h3,h4,h5⟩
  · exact fun h => ⟨h.correct,h.increase,h.mono,h.cover,h.cont,h.test⟩

theorem prefix_iff_graphs {C : LadderTable} (hc : ω₁ < c) :
    PrefixReads C a b c hc A ↔ ∃ R : Graphs c, R.Valid (table C) a b A := by
  rw [prefix_iff_verify hc]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨encode w,(valid_iff w).mpr hw⟩
  · rintro ⟨R,h⟩
    obtain ⟨w,rfl⟩ := exists_encode h.1
    exact ⟨w,(valid_iff w).mp h⟩

end Graphs
end Moore.Reading.Check
