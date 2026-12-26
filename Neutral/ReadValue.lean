import Neutral.MeasRequest
/-! Boolean-valued constant-word readings. Ground filtrations suffice.
Each tail cutoff is selected locally, after fixing one limit index. -/
namespace Neutral.Random
open Moore Moore.Reading Moore.Game Ordinal MeasureTheory Set Compact
open Continuum.Value (some_at all_at)
open scoped Classical
noncomputable section

structure Route where
  a : O
  b : O
  c : O
  ma : ω₁ < a
  ab : a < b
  bc : b < c
  small : c < ω_ 2
  F : Chain c.ToType
  initial : ∀ i, InitialMu (F.node i)
  strict : StrictMono (fun i => otp (F.node i) ω₁)
  indices : ∀ δ, Limit δ → ValidIndex (otp (F.node δ) ω₁) ∧ ValidIndex (otp (F.node δ) a) ∧
    ValidIndex (otp (F.node δ) b) ∧ ValidIndex (otp (F.node δ) c)
  bounds : ∀ i j, i < j → CutBound (F.node i) (F.node j) a ∧
    CutBound (F.node i) (F.node j) b ∧ CutBound (F.node i) (F.node j) c

namespace Route
def tag (s : Route) := address s.ab s.bc s.small

def segment (s : Route) (r : Word) (C : LadderTable) (δ t : I) : Prop :=
  LadderAt C (otp (s.F.node δ) ω₁) ∧
    ∀ j < δ, t < j → Pass C s.a s.b (s.ma.trans (s.ab.trans s.bc)) (s.F.node j) (s.F.node δ) r

theorem correct {s : Route} {r : Word} {C : LadderTable}
    (h : ∀ δ, Limit δ → ∃ t < δ, s.segment r C δ t) : Direct C s.tag r := by
  apply direct_intro s.ma s.ab s.bc s.small
  refine ⟨s.F,s.initial,s.strict,fun δ l => ?_⟩
  obtain ⟨t,v,w,p⟩ := h δ l
  exact ⟨w,t,v,p⟩

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {C : Ω → LadderTable} {p : Neutral.Random.Condition μ}

def value (s : Route) (μ : Measure Ω) (C : Ω → LadderTable) (r : Word) : B μ :=
  ⨅ δ : I, ⨅ _ : Limit δ, ⨆ t : Iio δ,
    localValue μ (fun x => s.segment r (C x) δ t.val)

theorem supply (ans : Compact.Solves) (lawful : law (μ.restrict p.val) C)
    (entries : Entries C) (r : Word) :
    ∃ s : Route, (s.value μ C r).atCond p := by
  let ν := μ.restrict p.val
  obtain ⟨P⟩ := bank ν C lawful entries
  let R := P.request ν C r
  obtain ⟨a,b,c,⟨S⟩⟩ := ans R
  let s : Route := ⟨a,b,c,S.ma,S.ab,S.bc,S.small,S.chain,S.initial,S.strict,S.indices,S.bounds⟩
  refine ⟨s,(all_at ..).mpr fun δ => (all_at ..).mpr fun l => (some_at ..).mpr ?_⟩
  intro q le
  obtain ⟨nm,cov⟩ := P.live ν C r S l
  obtain ⟨u,h,n,w⟩ := select (μ := μ) (p := p) (P := fun n (x : Ω) => x ∈ R.live a b (S.chain.node δ) n)
    nm cov le
  obtain ⟨t,v,g⟩ := S.above δ l n
  refine ⟨u,h,⟨t,v⟩,Holds.value ?_⟩
  exact Filter.Eventually.mono w fun x hx =>
    ⟨(R.family a b _ n).mu.good ⟨x,hx⟩,fun j m z => g j m z x hx⟩

end Route
end
end Neutral.Random
