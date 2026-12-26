import Neutral.Catalog
import Moore.PsiPins
/-! Transfer of the simultaneous tail test from a label to a full
arbitrary name. Soundness of a pin is required on every marked row,
so we first discard all marks outside the four rows actually used. -/
namespace Neutral.Local
open Moore Moore.Reading Moore.Iteration Moore.PsiBool Ordinal Set
open Continuum (Value Index)
open Continuum.BooleanTest (pull)
open scoped Classical
noncomputable section
variable {P S : Type} [Preorder P] [Preorder S]
abbrev Ord := Ordinal.{0}

def toMu (a : Ord) : Mu :=
  if h : a < ω₁ then PsiBool.index h else ToType.mk ⟨0,by rw [Cardinal.ord_aleph]; exact omega_pos _⟩

def keep (d : Four) (m : Mark) : Mark :=
  fun a => if toMu a ∈ range d then m a else fun _ _ => False

theorem keep_eq {a : Ord} {d : Four} (h : toMu a ∈ range d) (m : Mark) :
    keep d m a = m a := ite_eq_left h

theorem guess_eq {a : Ord} {d : Four} (h : toMu a ∈ range d) (m : Mark) :
    Mark.guess (keep d m) a = Mark.guess m a := by
  funext n
  simp only [Mark.guess,keep_eq h]

theorem locked {a : Ord} {d : Four} (h : toMu a ∈ range d) (m : Mark) (γ : Ord) :
    Mark.Locked (keep d m) a γ ↔ Mark.Locked m a γ := by
  simp only [Mark.Locked,guess_eq h,keep_eq h]

variable {a b c : Ord} {hc : ω₁ < c} {X Y : Set c.ToType} {u : Moore.Word}
def needed (a b : Ord) (Y : Set c.ToType) : Four :=
  ![toMu (otp Y ω₁),toMu (otp Y a),toMu (otp Y b),toMu (otp Y c)]

theorem trim {m : Mark} (h : Mark.Yes m a b hc X Y u) :
    Mark.Yes (keep (needed a b Y) m) a b hc X Y u := by
  let d := needed a b Y
  have hm : toMu (otp Y ω₁) ∈ range d := ⟨0,rfl⟩
  have ha : toMu (otp Y a) ∈ range d := ⟨1,rfl⟩
  have hb : toMu (otp Y b) ∈ range d := ⟨2,rfl⟩
  have hc' : toMu (otp Y c) ∈ range d := ⟨3,rfl⟩
  change Mark.Yes (keep d m) _ _ _ _ _ _
  simpa only [Mark.Yes,Mark.Ready,Mark.Locks,locked hm,locked ha,locked hb,locked hc',
    Pass,oscillation,imageHeights,guess_eq hm,guess_eq ha,guess_eq hb,guess_eq hc'] using h

theorem change {C D : Iteration.Table P} {p : P}
    (e : Matches p C D (needed a b Y)) (h : ProperPair a b hc X Y u D p) :
    ProperPair a b hc X Y u C p := by
  obtain ⟨m,good,pass⟩ := h.pins
  refine ⟨h.first,h.second,h.last,_,?_,trim pass⟩
  intro δ lt lim n x k
  by_cases hδ : toMu δ ∈ range (needed a b Y)
  · rw [keep_eq hδ] at k
    obtain ⟨i,ei,hi⟩ := good δ lt lim n x k
    obtain ⟨j,eq⟩ := hδ
    rw [toMu,dite_eq_left lt] at eq
    have hl : Order.IsSuccLimit ((needed a b Y) j).toOrd.val := by
      rw [eq]; change Order.IsSuccLimit (point (PsiBool.index lt)); rwa [point_index]
    have b := e j hl n i p le_rfl
    rw [eq] at b
    exact ⟨i,ei,b.mpr hi⟩
  · simp [keep,hδ] at k

theorem pull_rows (π : Continuum.Projection P S) {τ : Cardinal.{0}}
    {L : Index τ → Iteration.Table S} (cat : LocalCatalog L)
    {C : Iteration.Table S} (good : Ladder C)
    {D : Iteration.Table P} (e : ∀ i p, (D i).atCond p ↔ (C i).atCond (π.proj p))
    (d : Four) (p : P) :
    ∃ q ≤ p, ∃ l, ∀ r ≤ q, Matches r D (fun i => pull π (L l i)) d := by
  obtain ⟨s,hs,l,hl⟩ := cat.2 C good d (π.proj p)
  obtain ⟨q,hq,b⟩ := π.lift p s hs
  refine ⟨q,hq,l,?_⟩
  intro r hr j lim n i t ht
  exact (e _ t).trans (hl j lim n i _ ((π.mono (ht.trans hr)).trans b))

/-- A single filtration whose node and word maps are independent of the test label.
This formulation deliberately does not require global surjectivity of the books. -/
structure Rows (P : Type) [Preorder P] (X : Type*) (a b c : Ord) (K : Key) where
  hc : ω₁ < c
  stream : PsiBool.Sequence P X
  node : X → Set c.ToType
  chart : X → Check.Chart c
  word : X → Moore.Word
  enum : X → ℕ → Branches.Level
  good : ∀ x, Check.Correct a b (node x) (chart x)
  height : ∀ x, (chart x).mu = stream.ht x
  limit : ∀ x, Order.IsSuccLimit (lv (stream.ht x))
  pres : ∀ x, Check.Presentation (stream.ht x) (word x) K (enum x)
  mono : ∀ {i j p x y}, stream.pick i p x → stream.pick j p y → i < j → node x ⊆ node y
  cover : ∀ p z, ∃ q ≤ p, ∃ i x, stream.pick i q x ∧ z ∈ node x
  cont : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∀ z ∈ node y, ∃ q ≤ p, ∃ i < δ, ∃ x, stream.pick i q x ∧ z ∈ node x

namespace Rows
variable {X : Type*} {K : Key} {τ : Cardinal.{0}} (R : Rows P X a b c K)

def Tail (C : Iteration.Table P) : Prop :=
  ∀ {δ p y}, Reading.Limit δ → R.stream.pick δ p y →
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, R.stream.pick i r x →
      ProperPair a b R.hc (R.node x) (R.node y) (R.word y) C r

def series (π : Continuum.Projection P S) {L : Index τ → Iteration.Table S}
    (cat : LocalCatalog L) (tails : ∀ l, R.Tail (fun t => pull π (L l t)))
    {C : Iteration.Table S} (good : Ladder C)
    {D : Iteration.Table P} (e : ∀ i p, (D i).atCond p ↔ (C i).atCond (π.proj p)) :
    Series P X a b c K D where
  hc := R.hc
  stream := R.stream
  node := R.node
  chart := R.chart
  word := R.word
  enum := R.enum
  good := R.good
  height := R.height
  limit := R.limit
  pres := R.pres
  mono := R.mono
  cover := R.cover
  cont := R.cont
  tail := by
    intro δ p y lim sel
    obtain ⟨q,l,i,k⟩ := pull_rows π cat good e (needed a b (R.node y)) p
    obtain ⟨v,b,t,td,pass⟩ := tails i lim (R.stream.lower l sel)
    refine ⟨v,b.trans l,t,td,?_⟩
    intro r hr n hn hn' x pick
    exact change (k r (hr.trans b)) (pass r hr n hn hn' x pick)

end Rows
end
end Neutral.Local
