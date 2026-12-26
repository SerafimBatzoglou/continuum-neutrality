import Moore.PathLayers

/-!
# Relabel the binary index and the side levels

CH permits even all countable ordinal-valued segments to be labelled
in ω₁. Using a single injection for the side nodes guarantees agreement
on overlaps. Relations are stored when the upper endpoint appears.
-/

namespace Moore.PathFamily
open Branches Set Cardinal
open scoped Classical
noncomputable section

variable {X : Type}

theorem seg_small (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (le : #X ≤ ℵ₁) :
    #(Seg X) ≤ #Level := by
  have row (i : Level) : #(Iio i → X) ≤ ℵ₁ := by
    rw [mk_arrow,lift_id,lift_id]
    have inf := (aleph0_pos.trans aleph0_lt_aleph_one).ne'
    have pow : (ℵ₁ : Cardinal.{0}) ^ ℵ₀ = ℵ₁ := by rw [← ch,← power_mul,aleph0_mul_aleph0]
    exact (power_le_power_right le).trans
      ((power_le_power_left inf (mk_le_aleph0_iff.mpr (initial_countable i).to_subtype)).trans_eq pow)
  rw [Seg,mk_sigma,level_card]
  apply (sum_le_sum _ (fun _ => ℵ₁) row).trans
  rw [sum_const,lift_id,lift_id,level_card,mul_eq_self aleph0_lt_aleph_one.le]

structure Labels where
  key : Seg Bool ↪ Level
  item : Seg Level ↪ Level

def labels (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Labels where
  key := Classical.choice ((le_def _ _).mp (seg_small ch
    ((mk_le_aleph0_iff.mpr (inferInstance : Countable Bool)).trans aleph0_lt_aleph_one.le)))
  item := Classical.choice ((le_def _ _).mp (seg_small ch level_card.le))

local instance : Nonempty Level := ⟨nat 0⟩

def inv [Nonempty X] (e : Seg X ↪ Level) : Level → Seg X :=
  letI : Nonempty (Seg X) := ⟨⟨nat 0,fun _ => Classical.arbitrary X⟩⟩
  Function.invFun e

@[simp] theorem inv_apply [Nonempty X] (e : Seg X ↪ Level) (x : Seg X) :
    inv e (e x) = x := by
  let _ : Nonempty (Seg X) := ⟨⟨nat 0,fun _ => Classical.arbitrary X⟩⟩
  exact Function.leftInverse_invFun e.injective x

theorem apply_inv [Nonempty X] {e : Seg X ↪ Level} {x : Level} (hx : x ∈ range e) :
    e (inv e x) = x := by
  obtain ⟨y,rfl⟩ := hx
  rw [inv_apply]

def relabel [Nonempty X] {D : Set Level} (e : Seg X ↪ Level)
    (good : ∀ u : D, u.val ∈ range e)
    (pred : ∀ u : D, ∀ i (h : i ≤ (inv e u.val).1), e (part (inv e u.val) i h) ∈ D) :
    Tree D where
  ht u := (inv e u.val).1
  rel u v := Initial (inv e u.val) (inv e v.val)
  refl _ := Initial.refl _
  trans := fun a b => a.trans b
  mono := fun a => a.1
  pred := by
    intro u i h
    refine ⟨⟨_,pred u i h⟩,?_⟩
    simp only [inv_apply]
    exact ⟨part_initial _ _ _,rfl⟩
  unique := by
    intro x y z xz yz eq
    have same := congrArg e (xz.unique yz eq)
    rw [apply_inv (good x),apply_inv (good y)] at same
    exact Subtype.ext same

structure System where
  L : Layers
  E : Labels

namespace System
variable (S : System)

def base : Tree (range S.E.key) :=
  relabel S.E.key (fun x => x.property) (fun _ _ _ => mem_range_self _)

def index (p : Path) : Branch S.base where
  node i := ⟨S.E.key (seg p i),mem_range_self _⟩
  height i := by simp [base,relabel,seg]
  chain := by
    intro i j le
    simp only [base,relabel,inv_apply]
    exact ⟨le,fun _ _ _ => rfl⟩

theorem index_inj : Function.Injective S.index := by
  intro p q eq
  funext j
  obtain ⟨i,h⟩ := next_level j
  have same : S.E.key (seg p i) = S.E.key (seg q i) :=
    congrArg (fun b : Branch S.base => (b.node i).val) eq
  exact seg_eq.mp (S.E.key.injective same) j h.1

def store (s : Level) (n : ℕ) (d : Bool) : Set Level :=
  let u := inv S.E.key s
  S.E.item '' S.L.level (seg (tagged (pad u) (n,d)) u.1)

def template : Template where
  domain := range S.E.key
  tree := S.base
  stored := S.store
  edge s n d x y := y ∈ S.store s n d ∧ Initial (inv S.E.item x) (inv S.E.item y)

theorem store_at (p : Path) (i : Level) (n : ℕ) (d : Bool) :
    S.store ((S.index p).node i).val n d =
      S.E.item '' S.L.level (seg (tagged p (n,d)) i) := by
  simp only [store,index,inv_apply]
  rw [show (seg p i).1 = i from rfl, tagged_local _ (padded p i)]

theorem along (p : Path) (n : ℕ) (d : Bool) :
    S.template.along (S.index p) n d = S.E.item '' S.L.vertices (tagged p (n,d)) := by
  ext x
  change (∃ i, x ∈ S.store ((S.index p).node i).val n d) ↔ _
  simp only [store_at]
  constructor
  · rintro ⟨i,y,hy,rfl⟩
    exact ⟨y,Layers.vertex hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨y.1,y,hy,rfl⟩

end System

end
end Moore.PathFamily

