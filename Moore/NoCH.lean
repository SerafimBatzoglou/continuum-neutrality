import Moore.Branches
import Moore.Counting

/-!
The lower bound uses all trees with node set contained in ω₁.
Under CH the full binary tree, including wide levels, has exactly that size.
-/
namespace Moore
open Cardinal Set Branches

/-- Semantic form of the quantified branch certificate. -/
def Phi : Prop :=
  ∀ (D : Set Level) (T : Tree D), Certificate T

namespace Relabel
variable {X Y : Type}

def push (T : Tree X) (e : X ≃ Y) : Tree Y where
  ht x := T.ht (e.symm x)
  rel x y := T.rel (e.symm x) (e.symm y)
  refl _ := T.refl _
  trans := T.trans
  mono := T.mono
  pred x i h := by
    obtain ⟨w,hw,he⟩ := T.pred (e.symm x) i h
    exact ⟨e w, by simpa, by simpa⟩
  unique := fun h k a => e.symm.injective (T.unique h k a)

def map (T : Tree X) (e : X ≃ Y) (B : Branch T) : Branch (push T e) where
  node i := e (B.node i)
  height i := by simp [push, B.height]
  chain := by
    intro i j h
    simpa [push] using B.chain h

theorem injective (T : Tree X) (e : X ≃ Y) : Function.Injective (map T e) := by
  intro B C eq
  apply Branch.ext
  funext i
  exact e.injective (congrArg (fun L : Branch (push T e) => L.node i) eq)

end Relabel

theorem Phi.bound (h : Phi) {X : Type} (T : Tree X) (small : #X ≤ ℵ₁) :
    #(Branch T) ≤ ℵ₁ := by
  rw [← level_card] at small
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp small
  let e := Equiv.ofInjective f f.injective
  exact (Cardinal.mk_le_of_injective (Relabel.injective T e)).trans
    (branch_bound (h (range f) (Relabel.push T e)))

namespace Binary

abbrev Node := Σ i : Level, (Iio i → Bool)

def Extends (x y : Node) : Prop :=
  x.1 ≤ y.1 ∧ ∀ (i : Level) (hx : i < x.1) (hy : i < y.1),
    x.2 ⟨i,hx⟩ = y.2 ⟨i,hy⟩

def tree : Tree Node where
  ht := Sigma.fst
  rel := Extends
  refl _ := ⟨le_rfl, fun _ _ _ => rfl⟩
  trans := by
    intro x y z h k
    exact ⟨h.1.trans k.1,fun i hi hj =>
      (h.2 i hi (hi.trans_le h.1)).trans (k.2 i (hi.trans_le h.1) hj)⟩
  mono := fun h => h.1
  pred x i h := by
    refine ⟨⟨i, fun j => x.2 ⟨j.val, lt_of_lt_of_le j.property h⟩⟩, ⟨h, ?_⟩, rfl⟩
    intro j hj hj'
    rfl
  unique := by
    rintro ⟨i,f⟩ ⟨j,g⟩ z h k eq
    change i = j at eq
    subst j
    have fg : f = g := by
      funext v
      have vz : v.val < z.1 := lt_of_lt_of_le v.property h.1
      exact (h.2 v.val v.property vz).trans (k.2 v.val v.property vz).symm
    rw [fg]

def path (f : Level → Bool) : Branch tree where
  node i := ⟨i, fun x => f x.val⟩
  height _ := rfl
  chain := fun h => ⟨h, fun _ _ _ => rfl⟩

theorem path_injective : Function.Injective path := by
  intro f g e
  funext i
  obtain ⟨j,hj⟩ := exists_strict_bound (countable_singleton i)
  let v : Iio j := ⟨i,hj i (mem_singleton _)⟩
  have eq : (⟨j, fun x => f x.val⟩ : Node) = ⟨j, fun x => g x.val⟩ :=
    congrArg (fun p : Branch tree => p.node j) e
  have eq' : (fun x : Iio j => f x.val) = fun x => g x.val := by
    simpa using eq
  exact congrFun eq' v

theorem node_card (ch : Cardinal.continuum.{0} = ℵ₁) : #Node = ℵ₁ := by
  refine le_antisymm ?_ ?_
  · rw [Node, Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ (fun _ : Level => ℵ₁) ?_).trans
    · rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, level_card,
        Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]
    · intro i
      let _ := (initial_countable i).to_subtype
      rw [mk_arrow, mk_bool, Cardinal.lift_id, Cardinal.lift_id, ← ch]
      exact Cardinal.power_le_power_left (by exact two_ne_zero) Cardinal.mk_le_aleph0
  · rw [← level_card]
    let g (i : Level) : Node := ⟨i, fun _ => false⟩
    exact Cardinal.mk_le_of_injective (f := g) (fun _ _ e => congrArg Sigma.fst e)

theorem many_branches : ℵ₁ < #(Branch tree) := by
  have h := Cardinal.mk_le_of_injective path_injective
  rw [mk_arrow, mk_bool, Cardinal.lift_id, Cardinal.lift_id, level_card] at h
  exact (Cardinal.cantor _).trans_le h

end Binary

theorem Phi.not_CH (h : Phi) : Cardinal.continuum.{0} ≠ ℵ₁ := by
  intro ch
  exact Binary.many_branches.not_ge (h.bound Binary.tree (Binary.node_card ch).le)

theorem Phi.lower (h : Phi) : ℵ_ (2 : Ordinal.{0}) ≤ 𝔠 := by
  have hs := Order.succ_le_of_lt (lt_of_le_of_ne aleph_one_le_continuum h.not_CH.symm)
  rwa [Cardinal.succ_aleph, one_add_one_eq_two] at hs

end Moore
