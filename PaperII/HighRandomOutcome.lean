import PaperII.HighRandomSize

/-! # The calibrated random extension of a collapsing prefix -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral Cardinal Moore.Iteration
variable {θ τ : Cardinal.{0}} (t : Local.Traces P)


def fixed (a : Random.Event X) : Event P X :=
  fun n => Mix.Name.pure ((Random.cut_onto a).choose n)

theorem fixed_at (a : Random.Event X) (p : P) :
    ∀ᶠ G in generic p, eval (fixed a) G = a := by
  let _ := cut_nonempty X
  filter_upwards [eventually_countable_forall.mpr fun n =>
    read_pure p ((Random.cut_onto a).choose n)] with G k
  apply Eq.trans _ (Random.cut_onto a).choose_spec
  unfold eval
  apply congrArg (Random.fromCuts (J := X))
  funext n
  exact k n

theorem fixed_small (a : Random.Event X) : Limited (fixed (P := P) a) := by
  apply (countable_range (Random.cut_onto a).choose).mono
  rintro x ⟨n,_,h⟩
  exact ⟨n,h⟩

theorem coin_nonzero (X : Type) : (⊤ : Random.Event X) ≠ ⊥ := by
  have p : Random.Condition (Random.cube X) := ⟨Set.univ,MeasurableSet.univ,
    by rw [MeasureTheory.measure_univ]; exact one_ne_zero⟩
  intro e
  have h : (⊤ : Random.Event X).atCond p := trivial
  rw [e] at h
  exact h

def Cond.high (p : P) : Cond P X :=
  ⟨p,fixed ⊤,fixed_small _,
    (fixed_at _ p).mono fun _ h k => coin_nonzero _ (h.symm.trans k)⟩

instance [Nonempty P] : Nonempty (Cond P X) := ⟨Cond.high (Classical.arbitrary P)⟩

abbrev Space (τ : Cardinal.{0}) := ℕ × Index τ
abbrev OrderP (P : Type) [Preorder P] (τ : Cardinal.{0}) := Cond P (Space τ)

theorem distinct {i j : Index τ} (u : i ≠ j) :
    (⨆ n : ℕ, Random.reals i n ⊓ (Random.reals j n)ᶜ) = ⊤ := by
  apply top_unique
  intro p _ q _
  obtain ⟨r,l,n,e,d⟩ := Random.distinct i j u q
  exact ⟨r,l,_,mem_range_self n,⟨e,d⟩⟩

include t in
theorem lower (τ : Cardinal.{0}) : SeparateReals (OrderP P τ) τ := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Index ℵ₀) :=
    Cardinal.eq.mp (mk_nat.trans (mk_ord_toType _).symm)
  let f (i : Index τ) (n : ℕ) : Value (OrderP P τ) := truth (fun _ => Random.reals i n)
  have d (i : Index τ) (n : ℕ) : Depicts (f i n) (fun _ => Random.reals i n) :=
    (Track.const _).depicts t
  refine ⟨fun i k => f i (e.symm k),?_⟩
  intro p i j u
  have h := Depicts.some t fun n => (d i n).inf ((d j n).compl t)
  have m := (h.at_iff p).mpr (Eventually.of_forall fun _ => le_top.trans_eq (distinct u).symm)
  obtain ⟨q,k,n,g⟩ := (Value.some_at ..).mp m p le_rfl
  exact ⟨q,k,e n,by simp only [e.symm_apply_apply]; exact g⟩

include t in
theorem outcome (h : θ.IsInaccessible) (fr : CHDom.Frame P θ) (s : #P ≤ θ)
    (b : θ ≤ τ) (d : τ ^ ℵ₀ ≤ τ) : Outcome (OrderP P τ) θ τ := by
  have i := h.aleph0_lt.le.trans b
  have l : #(Space τ) ≤ τ := by
    rw [Space,mk_prod,lift_id,lift_id,mk_nat,mk_ord_toType]
    exact mul_le_of_le i i le_rfl
  have w := size h s fr.chain b l d
  have m := frame t (Space τ) h fr
  exact ⟨w,m.chain,m.second,fun _ k => preserved_above h.isRegular h.aleph0_lt m.chain k,
    Local.enumerates (traces t _) i d w, lower t _⟩

end
end PaperII.HighRandom
