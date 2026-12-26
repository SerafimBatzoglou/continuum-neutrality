import Neutral.ReadValue
/-! For a single real returned by the Borel representation theorem,
all ordinal labels and ranks can be fixed in the ground. Its truth
assignment has measurable Boolean coordinates. -/
namespace Neutral.Random
open Moore Moore.Reading MeasureTheory Set Probability Code
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {δ : I} {r : Word} {v ρ : ℕ → I}
  {Z : Input Ω}

theorem measurable_leaf (h : Valid r δ v ρ) (s : Z.full ≤ m) (i : ℕ) :
    MeasurableSet {x | Leaf (Z.C x) (past (Z.X x) δ) r v i} := by
  let A := {x : Ω | bit r 1 i 0}
  let X := ⋃ j, ⋃ k, ⋃ (_ : xTest r i j k), {x | Z.X x (v j) k = true}
  let C := ⋃ j, ⋃ k, ⋃ l, ⋃ (_ : cTest r i j k l), {x |
    Z.C x (v j).toOrd.val k = (v l).toOrd.val}
  have a : MeasurableSet A := by by_cases t : bit r 1 i 0 <;> simp [A,t]
  have b : MeasurableSet X := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => s _ (Z.current _ k)
  have c : MeasurableSet C := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun g => s _
      (MeasurableSpace.measurableSet_generateFrom (.inr ⟨v j,h.2.2.2 i j k l g,k,v l,rfl⟩))
  have e : {x | Leaf (Z.C x) (past (Z.X x) δ) r v i} = A ∪ (X ∪ C) := by
    ext x
    simp only [Leaf,mem_ofPred_eq,A,X,C,mem_union,mem_iUnion,past]
    refine or_congr Iff.rfl (or_congr ?_ (by simp only [exists_prop]))
    refine exists_congr fun j => exists_congr fun k => ?_
    exact ⟨fun ⟨t,_,u⟩ => ⟨t,u⟩,fun ⟨t,u⟩ => ⟨t,h.2.2.1 i j k t,u⟩⟩
  rw [e]
  exact a.union (b.union c)

theorem measurable_truth (h : Valid r δ v ρ) (s : Z.full ≤ m) {T : Ω → Word}
    (w : ∀ x, Truth (Z.C x) (past (Z.X x) δ) r v (T x)) : BitMeas m T := by
  have go (ξ : I) : ∀ i, ρ i = ξ → MeasurableSet {x | T x i = true} := by
    induction ξ using WellFounded.induction (wellFounded_lt (α := I)) with
    | h ξ ih =>
      intro i ei
      let E := {x | Leaf (Z.C x) (past (Z.X x) δ) r v i}
      let F := ⋃ j, ⋃ (_ : bit r 2 i j), {x | T x j = true}
      have f : MeasurableSet F := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun g =>
        ih _ (ei ▸ h.2.1 i j g) j rfl
      rw [show {x | T x i = true} = Eᶜ ∩ Fᶜ by
        ext x; simp only [mem_inter_iff,mem_compl_iff,E,F,mem_iUnion,mem_ofPred_eq,exists_prop]; exact w x i]
      exact (measurable_leaf h s i).compl.inter f.compl
  exact fun i => go _ i rfl

structure Computation (Z : Input Ω) (δ : I) (r : Word) (F : Ω → Word) where
  v : ℕ → I
  rank : ℕ → I
  T : Ω → Word
  valid : Valid r δ v rank
  truth : ∀ x, Truth (Z.C x) (past (Z.X x) δ) r v (T x)
  roots : ∀ x k, F x k = T x (2*k)
  measurable : BitMeas m T

theorem compute [Nonempty Ω] {F : Ω → Word} (s : Z.full ≤ m) (a : BitMeas (Z.earlier δ) F) :
    ∃ r, Nonempty (Computation Z δ r F) := by
  obtain ⟨r,h⟩ := ground_code a
  choose v ρ t p q k using h
  obtain ⟨z⟩ := ‹Nonempty Ω›
  have tr (x) : Truth (Z.C x) (past (Z.X x) δ) r (v z) (t x) :=
    collapse_unique (p x).1 (p z).1 ▸ q x
  exact ⟨r,⟨v z,ρ z,t,p z,tr,k,measurable_truth (p z) s tr⟩⟩
end
end Neutral.Random
