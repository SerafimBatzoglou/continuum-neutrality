import Neutral.ATest
/-! Recursively apply the one-instance rule. Unused slots are
filled using the empty tuple of sets. -/
namespace Neutral.Long.Aside
open Moore Continuum Cardinal Set ListStep.Prefix
open Moore.Iteration (Surjects)
open scoped Classical
noncomputable section
variable {θ : K} {M : K → Prop} {L : Book θ}

def emptyName (θ : K) (P : Type) : SmallName θ P :=
  .node Empty (by simp) Empty.elim Empty.elim

theorem vacant {P : Type} [Preorder P] [Nonempty P] (h : θ.IsInaccessible) (a : Logic.Claim) :
    Ready a (fun _ => emptyName θ P) ∧ ∀ _ : Option a.U, Narrow (emptyName θ P) := by
  have n : Narrow (emptyName θ P) := by
    rw [emptyName,Narrow,mk_empty]
    exact ⟨aleph0_pos.trans h.aleph0_lt,fun i => i.elim⟩
  refine ⟨?_,fun _ => n⟩
  intro k p
  have l := aleph0_lt_aleph_one.le
  have v : SmallName.Packed ℵ₁ (SmallName.interpretation (emptyName θ P)) := by
    rw [emptyName,SmallName.interpretation]
    exact SmallName.Packed.of_members l (show #Empty ≤ ℵ₁ by simp)
      (fun i => Empty.elim i)
  obtain ⟨I,size,f,cl,i,e⟩ := v
  apply (SmallName.Internal.small_iff _ ℵ₁ p).mpr
  intro q _
  obtain ⟨g,m⟩ := SmallName.family_cover f size q
  exact ⟨q,le_rfl,_,_,e ▸ SmallName.family_entry f i q,SmallName.closed_transitive f cl q,m⟩

variable {s : Source θ M} {a : Logic.Claim} {t : Tests (Labels s)}

theorem advances (pr : Preservation t) (r : Single s a t) : Advances (Scheduled s a t) := by
  intro W i v
  have y : Safe (Allowed t) W (Iio i) := fun j k => (v j k).1
  have total := pr.prior W i y
  have high := prior_high (i := i) (W := W) fun j k => (y j k).1
  let _ := W.before i
  by_cases u : ∃ x : Question θ a (Whole (Labels s)), agenda θ _ i = some x ∧ Ready a (front x i)
  · obtain ⟨x,m,z⟩ := u
    obtain ⟨F,h,d,b⟩ := next_order r i _ total high _ z
      (fun k => (x k).property.map _)
    refine ⟨F,h,d,fun w e _ => ?_⟩
    cases e.symm.trans m
    exact b
  obtain ⟨z,n⟩ := vacant (P := Past (Labels s) i) s.inaccessible a
  obtain ⟨F,h,d,_⟩ := next_order r i _ total high _ z n
  exact ⟨F,h,d,fun w e k => (u ⟨w,e,k⟩).elim⟩

abbrev order (s : Source θ M) (a : Logic.Claim) (t : Tests (Labels s)) :=
  iterate (Scheduled s a t)

theorem valid (pr : Preservation t) (r : Single s a t) : (order s a t).Valid :=
  fun i => (works (advances pr r) i).1.1
theorem drops (pr : Preservation t) (r : Single s a t) : (order s a t).Drops :=
  fun i => (works (advances pr r) i).2.1
theorem total (pr : Preservation t) (r : Single s a t) :
    @TotalProper (Whole (Labels s)) (order s a t).last :=
  pr.limit _ fun i _ => (works (advances pr r) i).1

end
end Neutral.Long.Aside
