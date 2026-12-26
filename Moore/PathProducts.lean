import Moore.PathSides

/-!
# From the synchronized product tree to the forcing product

First bring every finite tuple to a common height. In an uncountable
family either two synchronized tuples coincide or the independent
product lemma supplies two comparable tuples. The upper one is a
common extension in the unrestricted product.
-/

namespace Moore.PathFamily
open Branches Set
open Mixed.Block (Node)
open scoped Classical
noncomputable section

variable {J I : Type} [Finite J] [Uncountable I]

theorem Layers.Independent.pair {L : Layers} (indep : L.Independent) (p : J → Path)
    (inj : Function.Injective p) (X : I → J → Seg Level)
    (sync : ∀ i, ∃ a, ∀ j, X i j ∈ L.level (seg (p j) a)) :
    ∃ u v : I, u ≠ v ∧ ∀ j, Initial (X u j) (X v j) := by
  let _ := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with emp|inh
  · obtain ⟨u,v,ne⟩ := exists_pair_ne I
    exact ⟨u,v,ne,fun j => isEmptyElim j⟩
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let f := p ∘ e
  let Y := fun i => X i ∘ e
  have ok (z) (m : z ∈ range Y) : L.synchronized f z := by
    obtain ⟨i,rfl⟩ := m
    obtain ⟨a,h⟩ := sync i
    exact ⟨a,fun j => h (e j)⟩
  by_contra no
  have injY : Function.Injective Y := by
    intro u v eq
    by_contra ne
    apply no
    refine ⟨u,v,ne,?_⟩
    intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    have h : X u (e k) = X v (e k) := congrFun eq k
    rw [h]
    exact Initial.refl _
  have anti : (range Y).Pairwise (fun x y => ¬∀ j, Strict (x j) (y j)) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ ne all
    apply no
    refine ⟨u,v,fun eq => ne (congrArg Y eq),?_⟩
    intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    exact (all k).1
  have cnt := indep _ (Fintype.card_pos) f (inj.comp e.injective) _ ok anti
  exact (not_countable_univ (α := I)) ((cnt.preimage injY).mono
    (show univ ⊆ Y ⁻¹' range Y from fun i _ => ⟨i,rfl⟩))

namespace System
variable (S : System)

abbrev orders (k : Path × Mark) := Node (S.side k.1 k.2.1 k.2.2).tree

theorem joint (indep : S.L.Independent) (ids : J → Path × Mark)
    (inj : Function.Injective ids) :
    Continuum.CCC ((j : J) → S.orders (ids j)) := by
  apply FS.ccc_of_pair
  intro U inst q
  let p (j : J) := Function.uncurry tagged (ids j)
  let T (j : J) := (S.side (ids j).1 (ids j).2.1 (ids j).2.2).tree
  have raise (u : U) : ∃ r : (j : J) → S.orders (ids j),
      r ≤ q u ∧ ∃ a, ∀ j, (T j).ht (r j).val = a := by
    let ht (j : J) := (T j).ht (q u j).val
    obtain ⟨a,ha⟩ := exists_strict_bound (countable_range ht)
    choose y h e using fun j => S.extend (ids j).1 (ids j).2.1 (ids j).2.2
      (q u j).val (ha (ht j) (mem_range_self j)).le
    exact ⟨fun j => ⟨y j⟩,fun j => h j,a,e⟩
  choose r low a same using raise
  let X (u : U) (j : J) :=
    S.read (ids j).1 (ids j).2.1 (ids j).2.2 (r u j).val
  have sync (u : U) : ∃ i, ∀ j, X u j ∈ S.L.level (seg (p j) i) := by
    refine ⟨a u,?_⟩
    intro j
    rw [← same u j]
    exact S.legitimate _ _ _ _
  obtain ⟨u,v,ne,all⟩ := indep.pair p (tagged_inj.comp inj) X sync
  have le : r v ≤ r u := fun j => (S.relation _ _ _ _ _).mpr (all j)
  exact ⟨u,v,ne,r v,le.trans (low u),low v⟩

def designated (indep : S.L.Independent) : Mixed.Block.Designated S.template Path where
  path := ⟨S.index,S.index_inj⟩
  trees := S.side
  roots := S.roots
  normal := S.normal
  split := S.split
  joint := fun _ _ f i => S.joint indep f i

end System
end
end Moore.PathFamily

