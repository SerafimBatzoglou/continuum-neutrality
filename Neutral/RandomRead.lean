import Neutral.Capture
import Neutral.DirectPFA
import Neutral.Coded
/-! Fixed witnesses for random names. At any one limit the property
holds almost everywhere. No uncountable intersection is taken. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal MeasureTheory Set
open scoped Classical
noncomputable section
variable {a b c : O} {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (C : Ω → LadderTable)

def law : Prop := ∀ η, ValidIndex η → ∀ᵐ x ∂μ, LadderAt (C x) η

def Entries : Prop := ∀ δ, AtLimit δ → ∀ n, ∀ i : I, MeasurableSet {x |
    C x δ.toOrd.val n = i.toOrd.val}

def Scheme (C : Ω → LadderTable) (μ : Measure Ω) (η : O) :=
  ∃ U : ℕ → Set Ω, Monotone U ∧ (∀ᵐ x ∂μ, ∃ n, x ∈ U n) ∧
    ∀ n (ι : Type) (e : ι → Ω), (∀ i, e i ∈ U n) → Row (C ∘ e) η

theorem scheme (h : law μ C) (e : Entries C) (η : O) (v : ValidIndex η) : Scheme C μ η := by
  let δ : I := ToType.mk ⟨η,v.1⟩
  have u : δ.toOrd.val = η := by simp [δ,ToType.toOrd]
  have l : AtLimit δ := by unfold AtLimit; rw [u]; exact v.2
  have ok : ∀ᵐ x ∂μ, LadderAt (C x) δ.toOrd.val := u.symm ▸ h η v
  obtain ⟨P,hP⟩ := capture μ C l ok (e δ l)
  refine ⟨fun n => {x | P.allows n (C x)},fun _ _ t _ w => P.increasing t w,hP,?_⟩
  intro n ι f g
  rw [← u]
  exact P.row (t := n) g

def readings (C : Ω → LadderTable) (μ : Measure Ω) (r : Word) : Prop :=
  ∃ (a b c : O) (l : ω₁ < a) (u : a < b) (v : b < c) (_ : c < ω_ 2)
    (F : Chain c.ToType), (∀ i, InitialMu (F.node i)) ∧
    StrictMono (fun i => otp (F.node i) ω₁) ∧
    ∀ δ, Limit δ → ∀ᵐ x ∂μ, LadderAt (C x) (otp (F.node δ) ω₁) ∧
      ∃ t < δ, ∀ j < δ, t < j →
        Pass (C x) a b (l.trans (u.trans v)) (F.node j) (F.node δ) r

theorem all_words (pfa : PhiTree.PFA) (h : law μ C) (e : Entries C) (r : Word) :
    readings C μ r := by
  let U (η : O) (n : ℕ) := if v : ValidIndex η then (scheme μ C h e η v).choose n else ∅
  have good (η) (v : ValidIndex η) : Monotone (U η) ∧ (∀ᵐ x ∂μ, ∃ n, x ∈ U η n) ∧
      ∀ n (ι : Type) (f : ι → Ω), (∀ i, f i ∈ U η n) → Row (C ∘ f) η := by
    simp only [U,dite_eq_left v]
    exact (scheme μ C h e η v).choose_spec
  have mono (η) : Monotone (U η) := by
    by_cases v : ValidIndex η
    · exact (good η v).1
    simp only [U,dite_eq_right v]
    exact monotone_const
  have row (η) (n : ℕ) (ι : Type) (f : ι → Ω) (g : ∀ i, f i ∈ U η n) :
      Row (C ∘ f) η := by
    by_cases v : ValidIndex η
    · exact (good η v).2.2 n ι f g
    have bad (i : ι) : False := by simpa only [U,dite_eq_right v,mem_empty_iff_false] using g i
    refine ⟨fun i => (bad i).elim,fun k => finite_empty.subset ?_,fun _ _ => ⟨0,fun i => (bad i).elim⟩⟩
    rintro _ ⟨i,_⟩
    exact (bad i).elim
  let R : Request := ⟨Ω,C,fun _ => r,U,mono,row⟩
  obtain ⟨a,b,c,⟨S⟩⟩ := solve pfa R
  refine ⟨a,b,c,S.ma,S.ab,S.bc,S.small,S.chain,S.initial,S.strict,?_⟩
  intro δ l
  obtain ⟨j,k,o,q⟩ := S.indices δ l
  filter_upwards [(good _ j).2.1,(good _ k).2.1,(good _ o).2.1,(good _ q).2.1] with x hj hk ho hq
  obtain ⟨t,ht⟩ := hj
  obtain ⟨v,hv⟩ := hk
  obtain ⟨s,hs⟩ := ho
  obtain ⟨w,hw⟩ := hq
  exact S.tail (i := x) (n := max (max t v) (max s w)) l
    ⟨mono _ (by omega) ht,mono _ (by omega) hv,mono _ (by omega) hs,mono _ (by omega) hw⟩

open Probability Probability.Input

/-- Simultaneous certificates, one for each candidate real. The same
ordinal δ works on the entire success event modulo the null ideal. -/
theorem random_certificate (pfa : PhiTree.PFA) (Z : Input Ω) (f : Ω → Writer)
    (hm : Z.full ≤ m) (hf : ∀ i s, MeasurableSet {x | f x i = s})
    (valid : law μ Z.C) :
    ∃ b : I → I, ∀ δ, AtLimit δ → (∀ i < δ, b i < δ) → ∃ r : Requests → Word,
      (∀ i, readings Z.C μ (r i)) ∧
      ∀ᵐ x ∂μ, x ∈ ⋃ j, Z.Success f δ j →
        ∃ i, Code.Eval (Z.C x) (past (Z.X x) δ) (r i) (Z.X x δ) := by
  have e : Entries Z.C := fun δ l n i => hm _ (MeasurableSpace.measurableSet_generateFrom
    (.inr ⟨δ,l,n,i,rfl⟩))
  obtain ⟨b,h⟩ := Z.coded f μ hm hf
  refine ⟨b,fun δ l k => ?_⟩
  obtain ⟨r,u⟩ := h δ l k
  exact ⟨r,fun i => all_words μ Z.C pfa valid e (r i),u⟩

end
end Neutral.Compact
