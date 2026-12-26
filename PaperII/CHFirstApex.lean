import PaperII.CHFirstIntervals

/-! # Cofinal scheduling and the upper bound on the first cut -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e}
open HighPath.Tag
open Neutral.ListStep
variable {D : Input P} {K : Cuts a b c} {e' : Mix.Coding (D.task K).system E}
    {R : Frame e'} {J : Type} [LinearOrder J] {M : J → Set (World e')} {r : P}
    {A : Set c.ToType} {i j : J} {bnd : WithTop J}
namespace Cofinal
variable {f : ℕ → J} (co : Cofinal i bnd f) (tw : Tower R M r)
    (V : R.MarksAt (⋃ n, M (f n)) A)

include co in
theorem mono : Monotone f := (strictMono_nat_of_lt_succ co.rise).monotone

omit [LinearOrder J] in
theorem part (M : J → Set (World e')) (f : ℕ → J) (n : ℕ) :
    M (f n) ⊆ ⋃ k, M (f k) := fun _ h => mem_iUnion.mpr ⟨n,h⟩

include co tw in
theorem apex : Desk R (⋃ n, M (f n)) := tw.union f co.mono

include co tw in
theorem gap (v : A.Finite) (n : ℕ) :
    otp (R.pts (M (f n)) A) ω₁ < otp (V.full ()) ω₁ := by
  let m := tw.good (f n)
  let j := tw.good (f (n+1))
  have d := (tw.knows _ _ (co.rise n).le).heights (M (f n))
    ⟨_,band_base (WithTop.coe_lt_coe.mpr (co.rise n)),rfl⟩
  have a := Frame.greater j.good d v (m.countPts v.countable) (j.init v.countable)
  apply a.trans_le
  apply type_mono
  have s : R.pts (M (f (n+1))) A ⊆ V.full () := by
    rw [Frame.all]
    exact Eval.mono (R.terms_mono (part M f _)) subset_union_left
  exact fun _ h => ⟨s h.1,h.2⟩

omit [LinearOrder J] in
theorem available {x} (v : x ∈ V.full ()) :
    ∃ n, x ∈ R.pts (M (f n)) (Frame.domain V) := by
  rw [Frame.all] at v
  obtain ⟨t,m,l,g,d⟩ := v
  obtain ⟨n,h⟩ := mem_iUnion.mp m
  exact ⟨n,t,h,l,g,d⟩

omit [LinearOrder J] in
theorem once {n} {x} (v : x ∈ R.pts (M (f n)) (Frame.domain V)) :
    ∃ z, x ∈ R.pts (M (f n)) (V.args z) := by
  obtain ⟨t,m,l,g,d⟩ := v
  obtain ⟨z,s⟩ := Frame.finite_args V g
  exact ⟨z,t,m,l,s,d⟩

omit [LinearOrder J] in
theorem add (n : ℕ) (t : Finset c.ToType)
    (s : ↑t ⊆ R.pts (M (f n)) (Frame.domain V)) (z : Finset Ix) :
    ∃ w ≥ z, ↑t ⊆ R.pts (M (f n)) (V.args w) := by
  induction t using Finset.induction_on generalizing z with
  | empty => exact ⟨z,le_rfl,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨w,k⟩ := once V (n := n) (s (Finset.mem_insert_self ..))
    obtain ⟨u,l,m⟩ := ih (fun _ b => s (Finset.mem_insert_of_mem b)) (z ∪ w)
    refine ⟨u,le_trans Finset.subset_union_left l,?_⟩
    rw [Finset.coe_insert]
    exact insert_subset (Eval.mono Subset.rfl
      (V.arg_mono (le_trans Finset.subset_union_right l)) k) m

include co tw in
theorem schedule (v : A.Finite) :
    ∃ t : ℕ → Finset c.ToType, (∀ n, ↑(t n) ⊆ R.pts (M (f n)) (Frame.domain V)) ∧
      ∀ x ∈ V.full (), ∃ n, x ∈ t n := by
  have cnt := v.countable.union (countable_range V.pt)
  have m := co.apex tw
  have small : (V.full ()).Countable := by rw [Frame.all]; exact m.countPts cnt
  obtain ⟨x,u,_⟩ := R.mu_bound m.good m.mu (Frame.domain V)
  obtain ⟨y,k⟩ := small.exists_eq_range ⟨x,by rwa [Frame.all]⟩
  let t (n : ℕ) := ((Finset.range (n+1)).image y).filter
    (fun x => x ∈ R.pts (M (f n)) (Frame.domain V))
  refine ⟨t,fun _ _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro z l
  obtain ⟨d,h⟩ := available V l
  obtain ⟨n,rfl⟩ := show z ∈ range y from k ▸ l
  exact ⟨max d n,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right ..)),rfl⟩,
    Eval.mono (R.terms_mono (tw.mono (co.mono (le_max_left ..)))) Subset.rfl h⟩⟩

end Cofinal

end
end PaperII.CHFirst
