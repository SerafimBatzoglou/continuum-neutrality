import Neutral.Recall

/-! Translate continuous towers closed under the explicit witness
operations into the hypotheses of the countable tower induction. -/
namespace Neutral.ListStep.Closure
open Moore Moore.Reading Moore.Iteration.Skolem Set
open scoped Classical
noncomputable section
variable {C : LadderTable} {g : GoodLadder C} {X : Stream}
    {H : I → Hull g X} {α : I}

structure Suitable (H : I → Hull g X) (α : I) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ α → (H i).mem ⊆ (H j).mem
  previous : ∀ i j, i < j → j ≤ α → historySet H i ⊆ (H j).mem
  continuous : ∀ j ≤ α, Limit j → ∀ a ∈ (H j).mem, ∃ i < j, a ∈ (H i).mem

namespace Suitable
variable (s : Suitable H α)

def tower : Tower g X α where
  ht i := (H i).height
  atLevel i := (H i).model
  lim i _ := (H i).limit
  inc := by
    intro i _ j hj ij
    exact ((H j).seen _).mp (s.previous i j ij hj (mem_insert _ _))
  cont := by
    intro j hj lim x l
    obtain ⟨i,k,m⟩ := s.continuous j hj lim _ (((H j).seen x).mpr l)
    exact ⟨i,k,((H i).seen x).mp m⟩

theorem continuous_tower : s.tower.Continuous := by
  intro j hj lim i ij n
  obtain ⟨m,d⟩ := (H j).has n
  obtain ⟨a,l,e⟩ := s.continuous j hj lim _ m
  have b := max_lt ij l
  obtain ⟨k,r⟩ := (H (max i a)).index
    (s.mono a _ (le_max_right ..) (b.le.trans hj) e) d
  exact ⟨max i a,le_max_left ..,b,fun _ t => s.mono _ _ b.le hj t,k,r.le⟩

theorem reflects : s.tower.Reflects := by
  intro i j k ij jk hk p m F fin low w h
  let G : Finset (Iio (H j).height × Piece) :=
    fin.toFinset.attach.image (fun x => (⟨x.val,low x.val (fin.mem_toFinset.mp x.property)⟩,w x.val))
  let r : Request H j := ⟨⟨i,ij⟩,⟨p,m⟩,G⟩
  have iff (q) : Fits H j r q ↔ s.tower.Segment i j p F w q := by
    refine and_congr_right fun _ => and_congr_right fun t => and_congr_left fun _ => ?_
    constructor
    · intro a x hx _
      let u : ↥fin.toFinset := ⟨x,fin.mem_toFinset.mpr hx⟩
      exact a _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ u))
    rintro a y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (show y ∈ G from hy)
    have b := fin.mem_toFinset.mp v.property
    exact a _ b ((low _ b).trans_eq t.symm)
  have ex := (exists_congr iff).mpr h
  refine ⟨chooseResponse H j r,s.previous _ _ jk hk (Or.inr ⟨r,rfl⟩),(iff _).mp ?_⟩
  rw [chooseResponse,dite_eq_left ex]
  exact ex.choose_spec

include s in
theorem master (p : Condition g X) (hp : cond p ∈ (H (Check.index 0)).mem)
    (start : Check.index 0 ≤ α) :
    ∃ q ≤ p, ∀ i ≤ α, ∀ E, ds E ∈ (H i).mem → dense E →
      ∃ r ∈ E, cond r ∈ (H i).mem ∧ q ≤ r := by
  obtain ⟨q,l,_,a⟩ := s.tower.tower_master s.continuous_tower s.reflects start p hp
  refine ⟨q,l,?_⟩
  intro i b E m d
  obtain ⟨n,rfl⟩ := (H i).index m d
  have z : Check.index 0 ≤ i := by
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change (Check.index 0).toOrd.val ≤ i.toOrd.val
    rw [Check.index_val (Ordinal.omega_pos _)]
    exact bot_le
  obtain ⟨r,h,e,t⟩ := a i z b n
  exact ⟨r,e,h,t⟩

end Suitable
end
end Neutral.ListStep.Closure
