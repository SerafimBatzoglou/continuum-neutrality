import Moore.Tuple
import Moore.Stage

/-!
Stored orders and domains, with no uniqueness assumption for unstated paths.
Given the separate side certificates for a single real, the decoder checks
all bits on exactly one path chosen for that real.
-/
namespace Moore
noncomputable section
open Branches Tuple Set Ordinal Reading

structure Template where
  domain : Set Level
  tree : Tree domain
  stored : Level → ℕ → Bool → Set Level
  edge : Level → ℕ → Bool → Level → Level → Prop

namespace Template
variable (T : Template)

def rows : Tuple.Field → Prop
  | .domain s => s ∈ T.domain
  | .order s t => ∃ x : T.domain, ∃ y : T.domain,
    x.val = s ∧ y.val = t ∧ x ≠ y ∧ T.tree.rel x y
  | .stored s n d v => v ∈ T.stored s n d
  | .edge s n d v w => v ≠ w ∧ T.edge s n d v w

def key : Key := pack T.rows

theorem vertices_eq : tables.vertices T.key = T.domain := by
  ext s
  exact mem_pack _ (.domain s)

def nodes (B : Branch T.tree) := range (fun i => (B.node i).val)

theorem path (B : Branch T.tree) : T.nodes B ∈ tables.Paths T.key := by
  let R (s t : Level) := tables.order s t ∈ T.key
  suffices ∃ U : Tree (tables.vertices T.key), (∀ x y, U.rel x y ↔ x = y ∨ R x.val y.val) ∧
      ∃ b : Branch U, T.nodes B = range (fun i => (b.node i).val) from this
  rw [T.vertices_eq]
  refine ⟨T.tree,?_,B,rfl⟩
  intro x y
  change T.tree.rel x y ↔ x = y ∨ position (.order x.val y.val) ∈ pack T.rows
  rw [mem_pack]
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (fun ne => ⟨x,y,rfl,rfl,ne,h⟩)
  · rintro (rfl|⟨x',y',ex,ey,_,h⟩)
    · exact T.tree.refl _
    · obtain rfl := Subtype.ext ex
      obtain rfl := Subtype.ext ey
      exact h

def along (B : Branch T.tree) (n : ℕ) (d : Bool) : Set Level :=
  {v | ∃ i, v ∈ T.stored (B.node i).val n d}

theorem domain_eq (B : Branch T.tree) (n : ℕ) (d : Bool) :
    tables.domainAlong T.key (T.nodes B) n d = T.along B n d := by
  ext v
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,(mem_pack T.rows (.stored (B.node i).val n d v)).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,mem_range_self i,(mem_pack T.rows (.stored (B.node i).val n d v)).mpr h⟩

structure AlongTree (B : Branch T.tree) (n : ℕ) (d : Bool) where
  tree : Tree (T.along B n d)
  runs : ∀ x y, tree.rel x y ↔ x = y ∨ ∃ i, T.edge (B.node i).val n d x.val y.val

theorem side_of {B : Branch T.tree} {n : ℕ} {d : Bool} (U : T.AlongTree B n d)
    (test : ∀ {D : Set Level}, Tree D → Prop) (h : test U.tree) :
    ∃ V, tables.side T.key (T.nodes B) n d V ∧ test V := by
  let R (s t : Level) := ∃ z ∈ T.nodes B, tables.edge z n d s t ∈ T.key
  suffices ∃ V : Tree (tables.domainAlong T.key (T.nodes B) n d),
      (∀ x y, V.rel x y ↔ x = y ∨ R x.val y.val) ∧ test V from this
  rw [T.domain_eq]
  refine ⟨U.tree,?_,h⟩
  intro x y
  rw [U.runs]
  by_cases e : x = y
  · simp [e]
  have ne : x.val ≠ y.val := fun h' => e (Subtype.ext h')
  rw [or_iff_right e,or_iff_right e]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_range_self i,
      (mem_pack T.rows (.edge (B.node i).val n d x.val y.val)).mpr ⟨ne,hi⟩⟩
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,((mem_pack T.rows (.edge (B.node i).val n d x.val y.val)).mp hi).2⟩

def Records (B : Branch T.tree) (r : Word) : Prop :=
  ∀ n, (∃ U : T.AlongTree B n (r n), Nonempty (Branch U.tree)) ∧
       (∃ V : T.AlongTree B n (!(r n)), Special V.tree)

theorem certified {B : Branch T.tree} {r : Word} (hr : T.Records B r) :
    ∃ p, tables.writes T.key p r := by
  refine ⟨⟨_,T.path B⟩,fun n => ?_⟩
  obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩ := hr n
  exact ⟨T.side_of U (fun U => Nonempty (Branch U)) hu,T.side_of V (fun V => Special V) hv⟩

end Template
end
end Moore
