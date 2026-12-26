import Neutral.AResult
import Neutral.Growth
/-! A uniform way to collapse a power set to the next cardinal.
This covers the initial CH step as well. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
abbrev K := Cardinal.{0}
abbrev O := Ordinal.{0}
variable {κ ρ θ : K} {X : Type}

structure MapTo (ρ : K) (X : Type) where
  s : Set (Index ρ × X)
  small : #s < ρ
  fn : ∀ {i x y}, (i,x) ∈ s → (i,y) ∈ s → x = y

namespace MapTo
instance : Preorder (MapTo ρ X) := Preorder.lift (fun p => OrderDual.toDual p.s)

theorem closed (h : RegularHeight ρ) : ShortClosed ρ (MapTo ρ X) := by
  intro i f d
  refine ⟨⟨⋃ j, (f j).s,Moore.ChainCondition.small_union h.reg (Index.small i)
    (fun j => (f j).small),?_⟩,fun j => subset_iUnion (fun j => (f j).s) j⟩
  intro k x y u v
  obtain ⟨a,m⟩ := mem_iUnion.mp u
  obtain ⟨b,n⟩ := mem_iUnion.mp v
  have s : (f a).s ⊆ (f (max a b)).s := d (le_max_left ..)
  have t : (f b).s ⊆ (f (max a b)).s := d (le_max_right ..)
  exact (f _).fn (s m) (t n)

theorem hit (h : RegularHeight ρ) (p : MapTo ρ X) (x : X) :
    ∃ q ≤ p, ∃ i, (i,x) ∈ q.s := by
  obtain ⟨i,_,k⟩ := not_subset.mp (show ¬ (Set.univ : Set (Index ρ)) ⊆ Prod.fst '' p.s by
    intro sub
    have l := (mk_le_mk_of_subset sub).trans_lt (mk_image_le.trans_lt p.small)
    rw [mk_univ,mk_ord_toType] at l
    exact l.false)
  refine ⟨⟨insert (i,x) p.s,?_,?_⟩,subset_insert _ _,i,mem_insert _ _⟩
  · apply (mk_insert_le ..).trans_lt
    exact add_lt_of_lt h.unct.le p.small (one_lt_aleph0.trans h.unct)
  rintro j y z (e|u) (f|v)
  · exact congrArg Prod.snd (e.trans f.symm)
  · exact (k ⟨_,v,congrArg Prod.fst e⟩).elim
  · exact (k ⟨_,u,congrArg Prod.fst f⟩).elim
  exact p.fn u v

theorem onto [Nonempty X] (h : RegularHeight ρ) :
    Surjects (MapTo ρ X) (Index ρ) X :=
  Iteration.from_partial (Classical.arbitrary X) (fun i x p => (i,x) ∈ p.s)
    (fun _ _ _ _ l m => l m) (fun _ _ _ p => p.fn) (hit h)

theorem small_poset (r : Long.Weak.Room θ) (k : ρ < θ) (s : #X < θ) :
    #(MapTo ρ X) < θ := by
  apply lt_of_le_of_lt _ (r.sets (r.prod ((mk_ord_toType ρ).trans_lt k) s))
  exact mk_le_of_injective (f := fun p : MapTo ρ X => p.s)
    (by rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e; cases e; rfl)

end MapTo
end
end Neutral.Adjust
