import Neutral.CHBook
/-! Descending a list request to one prefix and raising it to a later
prefix. The positive supports are Moore's antichains for single bits. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]
open BooleanTest (pull pull_join)
open Moore.Iteration (readSet positive)

structure Cut (P R : Type) [Preorder P] [Preorder R] extends SmallName.Extension P R where
  left : Function.LeftInverse proj send

namespace Cut
variable (π : Cut P R)

def map : Projection R P where
  proj := π.proj
  mono := π.mono
  lift r q l := by
    obtain ⟨t,h,e⟩ := π.lift r q l
    exact ⟨t,h,e.le⟩

theorem bits {s : Set R} (h : s ⊆ range π.send) :
    readSet s = pull π.map (readSet (π.proj '' s)) := by
  have e (a) (m : a ∈ s) : π.send (π.proj a) = a := by
    obtain ⟨u,rfl⟩ := h m
    rw [π.left u]
  apply Value.ext
  intro r
  constructor
  · intro h q l
    obtain ⟨t,b,z⟩ := π.lift r q l
    obtain ⟨u,k,a,w,d⟩ := h t b
    exact ⟨_,(π.mono k).trans_eq z,_,mem_image_of_mem _ w,π.mono d⟩
  intro a q k
  obtain ⟨u,l,_,⟨z,m,rfl⟩,b⟩ := a _ (π.mono k)
  obtain ⟨t,d,f⟩ := π.lift q u l
  refine ⟨_,d,z,m,?_⟩
  have v := (π.le t _).mpr (f.le.trans b)
  rwa [e z m] at v

def extend (N : Input P) : Input R where
  C t := pull π.map (N.C t)
  X i n := pull π.map (N.X i n)
  good := by
    intro d m p
    obtain ⟨a,b,c,f,g⟩ := N.good d m (π.proj p)
    refine ⟨fun n => ?_,b,c,f,fun i h => ?_⟩
    · rw [← pull_join]
      exact a n
    simp only [← pull_join]
    exact g i h

theorem descend (M : Input R) (D : Cell → Value P)
    (e : ∀ a, atCell M a = pull π.map (D a)) :
    ∃ N, UBool.ExtendsInput π.map M N := by
  let C (t) := D (.inl t)
  have same (t) : M.C t = pull π.map (C t) := e (.inl t)
  refine ⟨⟨C,?_,fun i n => D (.inr (i,n))⟩,same,fun i n => e (.inr (i,n))⟩
  intro d m p
  obtain ⟨a,b,c,f,g⟩ := M.good d m (π.send p)
  have atp (t) (v : (C t).atCond p) : (M.C t).atCond (π.send p) := by
    rw [same]
    exact (C t).down (π.left p).le v
  refine ⟨fun n => ?_,fun _ _ _ u v => b _ _ _ (atp _ u) (atp _ v),
    fun _ _ u => c _ _ (atp _ u),fun _ _ l _ _ u v => f _ _ l _ _ (atp _ u) (atp _ v),?_⟩
  · apply Value.down _ (π.left p).ge
    change (pull π.map (⨆ i, C (d,n,i))).atCond (π.send p)
    simp only [pull_join,← same]
    exact a n
  · intro i l
    apply Value.down _ (π.left p).ge
    change (pull π.map (⨆ n, ⨆ j : Ici i, C (d,n,j.val))).atCond (π.send p)
    simp only [pull_join,← same]
    exact g i l

end Cut

theorem supported (M : Input R) (cc : ChainCondition two R) :
    ∃ s : Set R, #s ≤ ℵ₁ ∧ ∀ {P : Type} [Preorder P] (π : Cut P R),
      s ⊆ range π.send → ∃ N, UBool.ExtendsInput π.map M N := by
  choose s a e using fun t => positive (atCell M t)
  refine ⟨⋃ t, s t, (mk_iUnion_le _).trans ((mul_le_mul' cell_size
    (ciSup_le' fun t => thin cc _ (a t))).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)),?_⟩
  intro P _ π h
  exact π.descend M (fun t => readSet (π.proj '' s t)) fun t =>
    (e t).symm.trans (π.bits (iUnion_subset_iff.mp h t))
end
end Neutral.CH
