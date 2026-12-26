import PaperII.HighRandomList
import PaperII.HighDelivery

/-! # Measurable choices of ladder indices

On the whole product of prefix evaluations and random points choose
the first indicated label, with a default if there is none. Every
coordinate is measurable already for the algebra of earlier events. -/
namespace PaperII.HighRandom
open Continuum Set Filter Neutral MeasureTheory Moore Moore.Reading Moore.PsiBool DBool Ordinal
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] {D : Data (Cond P X)} {p q : Cond P X} {δ : I}
    (t : Local.Traces P)
namespace ReadPred
open Continuum.Value (some_at all_at imp_at)

theorem select {A J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J]
    {M : MeasurableSpace A} (d : J) (U : J → Set A) (m : ∀ i, MeasurableSet[M] (U i)) :
    ∃ f : A → J, (∀ i, MeasurableSet[M] {x | f x = i}) ∧
      ∀ x, (∃ i, x ∈ U i) → x ∈ U (f x) := by
  let _ := M
  let R (x : A) := {i | x ∈ U i}
  let f (x) := if h : (R x).Nonempty then wellFounded_lt.min (R x) h else d
  refine ⟨f,fun i => ?_,fun x h => ?_⟩
  · have eq : {x | f x = i} = (U i \ ⋃ j : Iio i, U j.val) ∪
        ({x | d = i} ∩ (⋃ j, U j)ᶜ) := by
      ext x
      simp only [mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_iUnion,mem_inter_iff,mem_compl_iff]
      by_cases h : (R x).Nonempty
      · have u := wellFounded_lt.min_mem (R x) h
        have k (j : J) (e : j ∈ R x) : ¬ j < wellFounded_lt.min (R x) h := wellFounded_lt.not_lt_min _ e
        simp only [f,dite_eq_left h,show ∃ j, x ∈ U j from h,not_true_eq_false,and_false,or_false]
        constructor
        · rintro rfl
          exact ⟨u,fun ⟨j,g⟩ => k j.val g j.property⟩
        rintro ⟨a,b⟩
        exact le_antisymm (le_of_not_gt (k i a)) (le_of_not_gt fun z => b ⟨⟨_,z⟩,u⟩)
      have a : ¬ x ∈ U i := fun g => h ⟨i,g⟩
      have b : ¬ ∃ j, x ∈ U j := h
      simp [f,h,a,b]
    rw [eq]
    exact ((m i).diff (MeasurableSet.iUnion fun j : Iio i => m j.val)).union
      ((show MeasurableSet {x : A | d = i} by by_cases a : d = i <;> simp [a]).inter
        (MeasurableSet.iUnion m).compl)
  have y : (R x).Nonempty := h
  unfold f
  rw [dite_eq_left y]
  exact wellFounded_lt.min_mem (R x) y

theorem level (e : Legal p D) (l : AtLimit δ) (n : ℕ) :
    (⨆ i : Iio δ, entry D (lv δ) n (lv i.val)).atCond p := by
  obtain ⟨T,h,c⟩ := e.schedule
  have lim : Order.IsSuccLimit (point (index (lv_lt δ))) := by rw [point_index]; exact l
  apply (some_at ..).mpr
  intro q b
  obtain ⟨r,k,y,m⟩ := (some_at ..).mp ((h _ lim q).1 n) q le_rfl
  let i := lev (point y)
  have lt : i < δ := by
    rw [← lv_ord,show lv i = _ from lv_lev (point_lt y),← point_index (lv_lt δ)]
    exact (PsiBool.points ..).mpr ((h _ lim r).2.2.1 _ _ m)
  refine ⟨r,k,⟨i,lt⟩,all_lv.mpr fun u => ?_⟩
  have row : Local r (D 5 [lv δ,n,lv u]) (i < u) := by
    intro s g
    rw [c _ _ _ (lv_lt _) (natCast_lt_omega0 n) (lv_lt _) s (g.trans (k.trans b)),
      compare_at h (lv_lt _) l m _ s g,← lv_ord,show lv i = _ from lv_lev (point_lt y)]
  exact (row.iff (Local.lt r i u)).of Iff.rfl

theorem every {J : Type} [Countable J] {A : J → JointPoint P X → Prop}
    (h : ∀ j, Holds p (A j)) : Holds p (fun x => ∀ j, A j x) := by
  unfold Holds at *
  filter_upwards [eventually_countable_forall.mpr h] with G b
  filter_upwards [ae_all_iff.mpr b] with x y using fun i j => y j i

theorem indices (e : Legal p D) (l : AtLimit δ) :
    ∃ a : ℕ → JointPoint P X → Iio δ,
      (∀ n i, MeasurableSet[earlier t p.stem D (Iio δ)] {x | a n x = i}) ∧
      Holds p (fun x => ∀ n : ℕ, x ∈ spot t (entry D (lv δ) n (lv (a n x).val))) := by
  have := (Branches.initial_countable δ).to_subtype
  let z (n : ℕ) (i : Iio δ) := spot t (entry D (lv δ) n (lv i.val))
  obtain ⟨_,_,i,_⟩ := (some_at ..).mp (level e l 0) p le_rfl
  have m (n : ℕ) (i : Iio δ) : MeasurableSet[earlier t p.stem D (Iio δ)] (z n i) :=
    prior_spot t (Prior.row l n i.val)
  choose a b u using fun n => select i (z n) (m n)
  refine ⟨a,b,every (A := fun n x => x ∈ z n (a n x)) ?_⟩
  intro n
  have d := Draw.some (fun i : Iio δ => drawn t (entry D (lv δ) n (lv i.val)) p.stem)
  have w : Holds p (· ∈ ⋃ i, z n i) := d.at_iff.mp (level e l n)
  filter_upwards [w] with G h
  filter_upwards [h] with x b using fun y => u n _ (mem_iUnion.mp (b y))

end ReadPred
end
end PaperII.HighRandom
