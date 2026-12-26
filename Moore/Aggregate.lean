import Moore.GroundSelector

/-!
Countably many sparse output families can be used at once. The
values obtained from a single answer may live in any universe.
-/
namespace Moore.Iteration.Skolem
open Traces Set
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B} {i : O}
  {R : Presentation F i} {I : Type} {X Y : Type*}

def Sparse.aggregate (cov : Relative.Cover (Cond F R)) (H : I → Sparse R X)
    (s : Set I) (cnt : s.Countable) (f : X → Set Y) (small : ∀ x, (f x).Countable) :
    Sparse R Y where
  output p := ⋃ j ∈ s, ⋃ x ∈ (H j).output p, f x
  down := by
    intro p q qp
    apply iUnion₂_mono
    intro j _
    exact biUnion_subset_biUnion_left ((H j).down qp)
  localCount := by
    intro p
    let _ := cnt.to_subtype
    let live (j : s) (q : Cond F R) := {x | ∃ r ≤ q, x ∈ (H j).output r}
    let D := fun j : s => {q | (live j q).Countable}
    obtain ⟨q,qp,red⟩ := cov s D p (fun j r _ => (H j).localCount r)
    choose C count sub meet using red
    have many : (⋃ j : s, ⋃ r ∈ C j, ⋃ x ∈ live j r, f x).Countable :=
      countable_iUnion fun j => (count j).biUnion fun r hr =>
        (show (live j r).Countable from sub j hr).biUnion fun x _ => small x
    refine ⟨q,qp,many.mono ?_⟩
    rintro y ⟨v,vq,h⟩
    obtain ⟨j,hj,w⟩ := mem_iUnion₂.mp h
    obtain ⟨x,m,fx⟩ := mem_iUnion₂.mp w
    obtain ⟨r,hr,t,tv,tr⟩ := meet ⟨j,hj⟩ v vq
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,mem_iUnion₂.mpr ⟨r,hr,mem_iUnion₂.mpr
      ⟨x,⟨t,tr,(H j).down tv m⟩,fx⟩⟩⟩

theorem Sparse.aggregate_mem {cov : Relative.Cover (Cond F R)}
    {H : I → Sparse R X} {s : Set I} {cnt : s.Countable} {f : X → Set Y}
    {small : ∀ x, (f x).Countable} {p : Cond F R} {j : I} {x : X}
    (hj : j ∈ s) (hx : x ∈ (H j).output p) :
    f x ⊆ (Sparse.aggregate cov H s cnt f small).output p :=
  fun _ h => mem_iUnion₂.mpr ⟨j,hj,mem_iUnion₂.mpr ⟨x,hx,h⟩⟩

end
end Moore.Iteration.Skolem
