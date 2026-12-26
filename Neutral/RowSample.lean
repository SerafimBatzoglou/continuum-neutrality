import Neutral.OnCone
import Neutral.InputNames
/-! Countable partitions for the limit rows of a scheduled ladder.
Strict increase and cofinality transfer separately at each limit. -/
namespace Neutral.Random
open Moore Moore.Reading Moore.PsiBool Moore.Branches Ordinal MeasureTheory Set
open Continuum (Value)
open Continuum.Value (some_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Iteration.Table (Condition μ)} {C : Ω → LadderTable}

def rowSplit (h : Iteration.Ladder T) (d : Lim) (n : ℕ) : Split μ (Iio d.val) where
  v j := T (index (lv_lt d.val),n,index (lv_lt j.val))
  all := by
    have lim : Order.IsSuccLimit (point (index (lv_lt d.val))) := by
      rw [point_index]; exact d.property
    refine top_unique fun p _ => (some_at ..).mpr ?_
    intro q _
    obtain ⟨r,l,i,a⟩ := (some_at ..).mp ((h _ lim q).1 n) q le_rfl
    have e : lev (point i) < d.val := by
      rw [← lv_ord,lv_lev (point_lt i),← point_index (lv_lt d.val)]
      exact (points ..).mpr ((h _ lim r).2.2.1 _ _ a)
    refine ⟨r,l,⟨_,e⟩,?_⟩
    have eq : index (lv_lt (lev (point i))) = i := (point_eq ..).mp (by
      rw [point_index,lv_lev (point_lt i)])
    rwa [eq]
  disjoint := by
    have lim : Order.IsSuccLimit (point (index (lv_lt d.val))) := by
      rw [point_index]; exact d.property
    intro j k ne
    refine bot_unique fun p v => ne (Subtype.ext (lv_inj ?_))
    have e := (point_eq ..).mpr ((h _ lim p).2.1 n _ _ v.1 v.2)
    simpa only [point_index] using e

def trivialSplit {J : Type} (j : J) (μ : Measure Ω) : Split μ J where
  v i := Value.const _ (i = j)
  all := top_unique fun _ _ => (some_at ..).mpr fun q _ => ⟨q,le_rfl,j,rfl⟩
  disjoint _ _ n := bot_unique fun _ e => n (Eq.trans e.1 (Eq.symm e.2))

variable [IsFiniteMeasure μ]

theorem sampleRows (h : Iteration.Ladder T) (X : I → ℕ → B μ) :
    ∃ Z : Probability.Input Ω, Z.full ≤ ‹MeasurableSpace Ω› ∧ Link T Z.C ∧
      ∀ i k, Represents (X i k) {x | Z.X x i k = true} := by
  let u : Raw μ := ⟨X,fun _ => trivialSplit ⟨0,fun _ => false⟩ μ,rowSplit h⟩
  obtain ⟨N,a,_,b,_⟩ := u.exists_names
  refine ⟨N.Z,N.measurable,?_,a⟩
  intro d hd lim n y lo
  have e : lev (point y) < lev d := by
    rw [← lv_ord,lv_lev hd,lv_lev (point_lt y)]
    exact lo
  have l : AtLimit (lev d) := by
    change Order.IsSuccLimit (lv (lev d))
    rwa [lv_lev hd]
  have k := b ⟨_,l⟩ n ⟨_,e⟩
  change Represents (T (index (lv_lt (lev d)),n,index (lv_lt (lev (point y)))))
    {x | N.Z.C x (lv (lev d)) n = lv (lev (point y))} at k
  have di : index (lv_lt (lev d)) = index hd := (point_eq ..).mp (by
    rw [point_index,point_index,lv_lev hd])
  have yi : index (lv_lt (lev (point y))) = y := (point_eq ..).mp (by
    rw [point_index,lv_lev (point_lt y)])
  rwa [di,yi,lv_lev hd,lv_lev (point_lt y)] at k

omit [IsFiniteMeasure μ] in
theorem decided (h : Iteration.Ladder T) (l : Link T C) {d : O} (u : Compact.ValidIndex d)
    {p : Condition μ} {n : ℕ} {y : Iteration.Mu}
    (a : (T (index u.1,n,y)).atCond p) :
    Holds p (fun x => C x d n = point y) :=
  Filter.Eventually.mono (pins_agree h l p u) fun _ b => b n _ ⟨u.1,y,rfl,a⟩

theorem ladderRow (h : Iteration.Ladder T) (l : Link T C) (d : I) (m : AtLimit d)
    (p : Condition μ) : Holds p (fun x => LadderAt (C x) (lv d)) := by
  have u : Compact.ValidIndex (lv d) := ⟨lv_lt _,m⟩
  have lim : Order.IsSuccLimit (point (index u.1)) := by rw [point_index]; exact u.2
  have inc : Holds p (fun x => ∀ n : ℕ, C x (lv d) n < C x (lv d) (n+1)) := by
    apply ae_all_iff.mpr
    intro n
    apply value_iff.mp
    intro q _
    obtain ⟨r,k,i,a⟩ := (some_at ..).mp ((h _ lim q).1 n) q le_rfl
    obtain ⟨s,b,j,v⟩ := (some_at ..).mp ((h _ lim r).1 (n+1)) r le_rfl
    have lt := (points ..).mpr ((h _ lim s).2.2.2.1 n (n+1) (Nat.lt_succ_self _) i j
      (Value.down _ b a) v)
    exact ⟨s,b.trans k,Filter.Eventually.mono
      (Filter.Eventually.and ((decided h l u a).down b) (decided h l u v))
      fun _ t => t.1.trans_lt (lt.trans_eq t.2.symm)⟩
  have low : Holds p (fun x => ∀ n, C x (lv d) n < lv d) := by
    apply ae_all_iff.mpr
    intro n
    apply value_iff.mp
    intro q _
    obtain ⟨r,k,i,a⟩ := (some_at ..).mp ((h _ lim q).1 n) q le_rfl
    have lt := ((points ..).mpr ((h _ lim r).2.2.1 _ _ a)).trans_eq (point_index _)
    exact ⟨r,k,Filter.Eventually.mono (decided h l u a) fun _ t => t.trans_lt lt⟩
  have hi : Holds p (fun x => ∀ i : Iio d, ∃ n, lv i.val ≤ C x (lv d) n) := by
    have : Countable (Iio d) := (initial_countable _).to_subtype
    apply ae_all_iff.mpr
    intro i
    apply value_iff.mp
    intro q _
    obtain ⟨r,k,g⟩ := lock h q u ((lv_ord ..).mpr i.property)
    obtain ⟨n,a,b⟩ := g r le_rfl
    exact ⟨r,k,Filter.Eventually.mono (pins_agree h l r u) fun _ t =>
      ⟨n,a.trans_eq (Mark.guess_eq t (b n le_rfl)).symm⟩⟩
  filter_upwards [inc,low,hi] with x a b f
  refine ⟨strictMono_nat_of_lt_succ a,b,fun ξ k => ?_⟩
  have e := lv_lev (k.trans (lv_lt d))
  simpa only [e] using f ⟨lev ξ,(lv_ord ..).mp (e.trans_lt k)⟩
end
end Neutral.Random
