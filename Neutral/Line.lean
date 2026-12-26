import Moore.PsiScan
import Neutral.ReadValue

/-! Direct reading rows. Adapted from Moore.PsiRows and PsiLocalTruth.
The word is constant. Only rows at limits need limit heights.
A single late pair may require one further refinement for its pins. -/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Cardinal Set Moore.Reading
open Continuum (Index)
universe u

structure Line (P : Type) [Preorder P] (X : Type u) (a b c : O) (C : Iteration.Table P) where
  hc : ω₁ < c
  stream : Sequence P X
  node : X → Set c.ToType
  chart : X → Check.Chart c
  word : Moore.Word
  enum : X → ℕ → Level
  good : ∀ x, Check.Correct a b (node x) (chart x)
  height : ∀ x, (chart x).mu = stream.ht x
  limit : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y → Order.IsSuccLimit (lv (stream.ht y))
  mono : ∀ {i j p x y}, stream.pick i p x → stream.pick j p y → i < j → node x ⊆ node y
  cover : ∀ p z, ∃ q ≤ p, ∃ i x, stream.pick i q x ∧ z ∈ node x
  cont : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∀ z ∈ node y, ∃ q ≤ p, ∃ i < δ, ∃ x, stream.pick i q x ∧ z ∈ node x
  base : P
  tail : ∀ {δ p y}, p ≤ base → Reading.Limit δ → stream.pick δ p y →
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, stream.pick i r x →
      ∃ v ≤ r, ProperPair a b hc (node x) (node y) word C v

namespace Line
open Reading
variable {X : Type u} {a b c : O} {C : Iteration.Table P}
    (R : Line P X a b c C) {i j : Level} {x y : X}

abbrev Scan := ℕ → ℕ → ℕ

def row (i : Level) : Choice P X :=
  ⟨R.stream.pick i,R.stream.lower,R.stream.same,R.stream.total i⟩

def obligation (δ j : Level) (p : P) (f : Scan) : Prop :=
  ∀ q ≤ p, ∀ x y, R.stream.pick j q x → R.stream.pick δ q y → j < δ →
    ProperPair a b R.hc (R.node x) (R.node y) (R.word) C q →
    ∃ m, SoundMark C q m ∧ Mark.Ready m a b (R.node x) (R.node y) ∧
      Check.Passes (Check.table (Mark.guess m)) a b (R.node x) (R.chart x) (R.chart y) (R.word) f

theorem scan_possible (δ j : Level) (p : P) : ∃ q ≤ p, ∃ f, R.obligation δ j q f := by
  by_cases h : ∃ q ≤ p, ∃ x y, R.stream.pick j q x ∧ R.stream.pick δ q y ∧ j < δ ∧
      ProperPair a b R.hc (R.node x) (R.node y) (R.word) C q
  · obtain ⟨q,l,x,y,m,n,e,t⟩ := h
    obtain ⟨d,s,ready,pass⟩ := t.pins
    obtain ⟨f,g⟩ := (Check.passes_iff (hc := R.hc) (R.mono m n e)
      (R.good x) (R.good y)).mpr pass
    refine ⟨q,l,f,?_⟩
    intro r k u v a b _ _
    obtain rfl := R.stream.same a (R.stream.lower k m)
    obtain rfl := R.stream.same b (R.stream.lower k n)
    refine ⟨d,?_,ready,g⟩
    intro δ lt lim n x j
    obtain ⟨y,eq,a⟩ := s δ lt lim n x j
    exact ⟨y,eq,Value.down _ k a⟩
  exact ⟨p,le_rfl,fun _ _ => 0,fun q k x y a b e t => (h ⟨q,k,x,y,a,b,e,t⟩).elim⟩

theorem scans (δ j : Level) : ∃ D : Choice P Scan, ∀ p f, D.pick p f → R.obligation δ j p f :=
  Choice.choose _ (R.scan_possible δ j) (fun _ _ _ l e q k => e q (k.trans l))

def scanner (δ j : Level) := (R.scans δ j).choose

end Line

end
end Moore.PsiBool
