import Moore.PathSegments

/-!
# The layer formulation of the external path construction

At a path p the α-th level depends only on p restricted to α. The
independence input refers to antichains of synchronized tuples in
the product *tree*. It does not refer to forcing compatibility in
the unrestricted product of the node orders.
-/

namespace Moore.PathFamily
open Branches Set Cardinal
open scoped Classical
noncomputable section

def Next (i j : Level) : Prop := i < j ∧ ∀ k, i < k → j ≤ k

theorem next_level (i : Level) : ∃ j, Next i j := by
  obtain ⟨j,h⟩ := exists_strict_bound (countable_singleton i)
  have ex : (Ioi i).Nonempty := ⟨j,h i rfl⟩
  obtain ⟨k,m,lo⟩ := wellFounded_lt.has_min _ ex
  exact ⟨k,m,fun b hb => le_of_not_gt (lo b hb)⟩

/-- These are the countability, coherence and prolific successor
clauses of the layer construction, restricted to binary indices. -/
structure Layers where
  level : Seg Bool → Set (Seg Level)
  small : ∀ s, (level s).Countable
  height : ∀ s x, x ∈ level s → x.1 = s.1
  root : ∀ p : Path, (level (seg p (nat 0))).Nonempty
  coherent : ∀ (p : Path) i j, i ≤ j → ∀ x,
    x ∈ level (seg p i) ↔ x.1 = i ∧ ∃ y ∈ level (seg p j), Initial x y
  prolific : ∀ (p : Path) i j, Next i j → ∀ x ∈ level (seg p i), ∀ n : ℕ,
    ∃ y ∈ level (seg p j), Initial x y ∧ ∃ h : i < y.1, y.2 ⟨i,h⟩ = nat n

def Strict {X : Type} (x y : Seg X) : Prop := Initial x y ∧ x.1 < y.1

namespace Layers
variable (L : Layers)

def synchronized {n : ℕ} (ps : Fin n → Path) (z : Fin n → Seg Level) : Prop :=
  ∃ i, ∀ j, z j ∈ L.level (seg (ps j) i)

def Independent : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ ps : Fin n → Path, Function.Injective ps →
    ∀ s : Set (Fin n → Seg Level), (∀ z ∈ s, L.synchronized ps z) →
      s.Pairwise (fun x y => ¬∀ j, Strict (x j) (y j)) → s.Countable

def vertices (p : Path) : Set (Seg Level) := {x | x ∈ L.level (seg p x.1)}

variable {L} {p : Path} {x : Seg Level} {i : Level}

theorem vertex (hx : x ∈ L.level (seg p i)) : x ∈ L.vertices p := by
  have e : x.1 = i := L.height _ _ hx
  change x ∈ L.level (seg p x.1)
  rwa [e]

theorem down (hx : x ∈ L.vertices p) (le : i ≤ x.1) : part x i le ∈ L.vertices p :=
  vertex ((L.coherent p i x.1 le _).mpr ⟨rfl,x,hx,part_initial x i le⟩)

theorem up (hx : x ∈ L.vertices p) (le : x.1 ≤ i) :
    ∃ y ∈ L.vertices p, Initial x y ∧ y.1 = i := by
  obtain ⟨y,hy,hxy⟩ := ((L.coherent p x.1 i le x).mp hx).2
  exact ⟨y,vertex hy,hxy,L.height _ _ hy⟩

theorem two (hx : x ∈ L.vertices p) :
    ∃ i, Next x.1 i ∧ ∃ y ∈ L.vertices p, ∃ z ∈ L.vertices p,
      Initial x y ∧ Initial x z ∧ y.1 = i ∧ z.1 = i ∧ y ≠ z := by
  obtain ⟨i,hi⟩ := next_level x.1
  obtain ⟨y,hy,xy,_,a⟩ := L.prolific p _ _ hi _ hx 0
  obtain ⟨z,hz,xz,_,b⟩ := L.prolific p _ _ hi _ hx 1
  refine ⟨i,hi,y,vertex hy,z,vertex hz,xy,xz,L.height _ _ hy,L.height _ _ hz,?_⟩
  rintro rfl
  exact Nat.zero_ne_one (nat_inj (a.symm.trans b))

end Layers

/-- External implication used in this development. The proof of
Brodsky–Rinot–Yadai, Theorem 5.5, supplies the coherent layers before
assembling the trees. -/
def BinaryLayerTheorem : Prop :=
  Diamond → ∃ L : Layers, L.Independent

end
end Moore.PathFamily
