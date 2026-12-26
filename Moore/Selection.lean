import Moore.Play
import Mathlib.Data.Finset.Powerset

/-!
# Monotone finite selections

From an inclusion-unbounded W choose W_s recursively on finite s, including
all W_t for proper subsets t of s. The union of W_s over the finite subsets
of X suffices as the hull. Every finite guard in this union fits in one W_s.
-/
namespace Moore.Game
open Set Moore.Reading

variable {Ω : Type} {W : Set (Set Ω)}

def Unbounded (W : Set (Set Ω)) : Prop :=
  ∀ s : Set Ω, s.Countable → ∃ x ∈ W, x.Countable ∧ s ⊆ x

structure Selection (W : Set (Set Ω)) where
  pick : Finset Ω → Set Ω
  mem : ∀ t, pick t ∈ W
  count : ∀ t, (pick t).Countable
  contains : ∀ t, ↑t ⊆ pick t
  mono : Monotone pick

theorem selection (h : Unbounded W) : Nonempty (Selection W) := by
  classical
  let T := {x : Set Ω // x ∈ W ∧ x.Countable}
  have step (s : Finset Ω) (f : ∀ t : Finset Ω, t.card < s.card → T) :
      ∃ x : T, ↑s ⊆ x.val ∧ ∀ (t : Finset Ω) (ht : t ⊂ s),
        (f t (Finset.card_lt_card ht)).val ⊆ x.val := by
    let P := {t : Finset Ω // t ⊂ s}
    have hf : {t : Finset Ω | t ⊂ s}.Finite :=
      s.ssubsets.finite_toSet.subset (fun _ ht => Finset.mem_ssubsets.mpr ht)
    let _ : Countable P := hf.countable.to_subtype
    let X : P → Set Ω := fun t => (f t.val (Finset.card_lt_card t.property)).val
    have hc : (⋃ t, X t).Countable := countable_iUnion fun t =>
      (f t.val (Finset.card_lt_card t.property)).property.2
    obtain ⟨x,hx,hc',hs⟩ := h _ (s.countable_toSet.union hc)
    exact ⟨⟨x,hx,hc'⟩,subset_union_left.trans hs,
      fun t ht => (subset_iUnion X ⟨t,ht⟩).trans (subset_union_right.trans hs)⟩
  choose F hF using step
  let f : Finset Ω → T := (measure Finset.card).wf.fix F
  have eq (s : Finset Ω) : f s = F s (fun t _ => f t) := WellFounded.fix_eq _ _ _
  refine ⟨⟨fun s => (f s).val,fun s => (f s).property.1,fun s => (f s).property.2,
    fun s => ?_,?_⟩⟩
  · rw [eq s]
    exact (hF _ _).1
  intro t s hts
  by_cases he : t = s
  · subst t
    exact Subset.rfl
  change (f t).val ⊆ (f s).val
  rw [eq s]
  exact (hF s (fun t _ => f t)).2 t (Finset.ssubset_iff_subset_ne.mpr ⟨hts,he⟩)

namespace Selection
variable (F : Selection W)

def hull (X : Set Ω) := {p | ∃ t : Finset Ω, ↑t ⊆ X ∧ p ∈ F.pick t}

theorem extendsHull (X : Set Ω) : X ⊆ F.hull X := by
  classical
  intro x hx
  exact ⟨{x},by simp [hx],F.contains {x} (by simp)⟩

theorem hull_mono : Monotone F.hull := by
  rintro X Y h p ⟨t,ht,hp⟩
  exact ⟨t,ht.trans h,hp⟩

theorem hull_count {X : Set Ω} (h : X.Countable) : (F.hull X).Countable := by
  let _ := h.to_subtype
  let g : Finset X → Finset Ω := Finset.map ⟨Subtype.val,Subtype.val_injective⟩
  apply (countable_iUnion (fun s : Finset X => F.count (g s))).mono
  rintro p ⟨t,ht,hp⟩
  let e : t ↪ X := ⟨fun x => ⟨x.val,ht x.property⟩,fun _ _ he =>
    Subtype.ext (congrArg (fun y : X => y.val) he)⟩
  apply mem_iUnion.mpr
  refine ⟨t.attach.map e,F.mono ?_ hp⟩
  intro a ha
  exact Finset.mem_map.mpr ⟨e ⟨a,ha⟩,Finset.mem_map.mpr
    ⟨⟨a,ha⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

theorem guard {X G : Set Ω} (fg : G.Finite) (h : G ⊆ F.hull X) :
    ∃ t : Finset Ω, ↑t ⊆ X ∧ G ⊆ F.pick t ∧ F.pick t ⊆ F.hull X := by
  classical
  suffices ∃ t : Finset Ω, ↑t ⊆ X ∧ G ⊆ F.pick t by
    obtain ⟨t,ht,hg⟩ := this
    exact ⟨t,ht,hg,fun p hp => ⟨t,ht,hp⟩⟩
  induction G, fg using Set.Finite.induction_on with
  | empty => exact ⟨∅,by simp,empty_subset _⟩
  | @insert x G _ _ ih =>
    obtain ⟨t,ht,hx⟩ := h (mem_insert _ _)
    obtain ⟨s,hs,hg⟩ := ih ((subset_insert _ _).trans h)
    exact ⟨t ∪ s,by rw [Finset.coe_union]; exact union_subset ht hs,
      insert_subset (F.mono Finset.subset_union_left hx)
        (hg.trans (F.mono Finset.subset_union_right))⟩

theorem hull_small {T : I → Set Ω} (h : Small T) (hm : Monotone T) :
    Small (fun ν => F.hull (T ν)) := by
  refine ⟨fun i => F.hull_count (h.count i),?_⟩
  rintro ν hl p ⟨t,ht,hp⟩
  have capture : ∀ G : Set Ω, G.Finite → G ⊆ T ν → ∃ i < ν, G ⊆ T i := by
    intro G fg
    induction G, fg using Set.Finite.induction_on with
    | empty =>
      obtain ⟨i,hi⟩ := hl.1
      exact fun _ => ⟨i,hi,empty_subset _⟩
    | @insert x G _ _ ih =>
      intro hg
      obtain ⟨i,hi,hx⟩ := h.cont ν hl x (hg (mem_insert _ _))
      obtain ⟨j,hj,hs⟩ := ih ((subset_insert _ _).trans hg)
      exact ⟨max i j,max_lt hi hj,insert_subset (hm (le_max_left _ _) hx)
        (hs.trans (hm (le_max_right _ _)))⟩
  obtain ⟨i,hi,hsub⟩ := capture _ t.finite_toSet ht
  exact ⟨i,hi,t,hsub,hp⟩

end Selection
end Moore.Game
