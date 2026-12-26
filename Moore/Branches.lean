import Mathlib.SetTheory.Cardinal.Regular

/-!
# Residual specialization

All heights below the first uncountable ordinal are represented by a small
type. The proofs below include the closure-point argument, so the branch
bound does not assume a club principle or the absence of weak Kurepa trees.
-/

namespace Moore.Branches

open Cardinal Ordinal Set

abbrev Level := (ω₁ : Ordinal.{0}).ToType

theorem level_card : #Level = ℵ₁ := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

theorem level_uncountable : Uncountable Level := by
  rw [← Cardinal.aleph0_lt_mk_iff, level_card]
  exact Cardinal.aleph0_lt_aleph_one

theorem initial_countable (i : Level) : (Iio i).Countable := by
  let f := Ordinal.typein (α := Level) LT.lt
  have hm : MapsTo f (Iio i) (Iio (f i)) := by
    intro j hj
    exact (Ordinal.typein_lt_typein LT.lt).mpr hj
  exact hm.countable_of_injOn f.injective.injOn
    (Cardinal.countable_Iio_of_lt_omega_one (Ordinal.typein_lt_self i))

theorem segment_countable (i : Level) : (Iic i).Countable := by
  rw [← Set.Iio_union_right]
  exact (initial_countable i).union (Set.countable_singleton i)

theorem exists_strict_bound {s : Set Level} (h : s.Countable) :
    ∃ i : Level, ∀ j ∈ s, j < i := by
  classical
  have hc : (⋃ j ∈ s, Iic j).Countable := h.biUnion fun j _ => segment_countable j
  have := level_uncountable
  by_contra! bad
  apply (Set.not_countable_univ (α := Level))
  refine hc.mono fun i _ => ?_
  obtain ⟨j,hj,hle⟩ := bad i
  exact mem_iUnion₂.mpr ⟨j,hj,hle⟩

/-- Closure points of an arbitrary function on ω₁ occur above every countable set. -/
theorem closure_point (f : Level → Level) {s : Set Level} (h : s.Countable) :
    ∃ δ : Level, (∀ i ∈ s, i < δ) ∧ ∀ i < δ, f i < δ := by
  classical
  obtain ⟨a, ha⟩ := exists_strict_bound h
  have step : ∀ i : Level, ∃ j, ∀ k ≤ i, f k < j := by
    intro i
    obtain ⟨j,hj⟩ := exists_strict_bound ((segment_countable i).image f)
    exact ⟨j, fun k hk => hj _ (mem_image_of_mem f hk)⟩
  choose g hg using step
  let X : ℕ → Level := Nat.rec a (fun _ i => g i)
  let U := {δ : Level | ∀ n, X n ≤ δ}
  have neU : U.Nonempty := by
    obtain ⟨δ,hδ⟩ := exists_strict_bound (countable_range X)
    exact ⟨δ, fun n => (hδ _ (mem_range_self n)).le⟩
  obtain ⟨δ, hδ, hmin⟩ := wellFounded_lt.has_min U neU
  refine ⟨δ, fun i hi => lt_of_lt_of_le (ha i hi) (hδ 0), ?_⟩
  intro i hi
  have hi' : ¬ ∀ n, X n ≤ i := fun hs => hmin i hs hi
  obtain ⟨n, hn⟩ := not_forall.mp hi'
  exact lt_of_lt_of_le (hg (X n) i (le_of_not_ge hn)) (hδ (n+1))

/-- A non-strict tree order. Heights may be absent, and levels may be wide. -/
structure Tree (X : Type) where
  ht : X → Level
  rel : X → X → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  mono : ∀ {x y}, rel x y → ht x ≤ ht y
  pred : ∀ x i, i ≤ ht x → ∃ y, rel y x ∧ ht y = i
  unique : ∀ {x y z}, rel x z → rel y z → ht x = ht y → x = y

variable {X : Type} {T : Tree X}

@[ext] structure Branch (T : Tree X) where
  node : Level → X
  height : ∀ i, T.ht (node i) = i
  chain : ∀ {i j}, i ≤ j → T.rel (node i) (node j)

def Separates (T : Tree X) (s : Set X) (f : X → ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → T.rel x y → f x = f y → x = y

def Special (T : Tree X) : Prop :=
  ∃ f, Separates T univ f

def Chain (T : Tree X) (s : Set X) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → T.rel x y ∨ T.rel y x

def Residual (L : Level → Option (Branch T)) : Set X :=
  {x | ∀ i < T.ht x, ∀ B, L i = some B → B.node (T.ht x) ≠ x}

def Certificate (T : Tree X) : Prop :=
  ∃ (L : Level → Option (Branch T)) (f : X → ℕ), Separates T (Residual L) f

theorem separated_chain_countable {s A : Set X} {f : X → ℕ}
    (hf : Separates T s f) (hs : A ⊆ s) (hc : Chain T A) : A.Countable := by
  refine Set.countable_iff_exists_injOn.mpr ⟨f, ?_⟩
  intro x hx y hy heq
  rcases hc hx hy with h|h
  · exact hf (hs hx) (hs hy) h heq
  · exact (hf (hs hy) (hs hx) h heq.symm).symm

theorem branch_range_chain (B : Branch T) : Chain T (range B.node) := by
  intro x y hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (le_total i j).imp B.chain B.chain

theorem no_branch_of_special (h : Special T) (B : Branch T) : False := by
  obtain ⟨f,hf⟩ := h
  have hc := separated_chain_countable hf (subset_univ _) (branch_range_chain B)
  obtain ⟨δ,hδ⟩ := exists_strict_bound (hc.image T.ht)
  exact lt_irrefl δ (hδ _ ⟨B.node δ,mem_range_self _, B.height δ⟩)

theorem unique_below {x y z : X} (hx : T.rel x z) (hy : T.rel y z)
    (h : T.ht x ≤ T.ht y) : T.rel x y := by
  obtain ⟨w,hw,he⟩ := T.pred y (T.ht x) h
  rwa [T.unique hx (T.trans hw hy) he.symm]

theorem persist_disagreement {B C : Branch T} {i j : Level} (h : B.node i ≠ C.node i)
    (hij : i ≤ j) : B.node j ≠ C.node j := by
  intro he
  have h' := B.chain hij
  rw [he] at h'
  exact h (T.unique h' (C.chain hij) ((B.height i).trans (C.height i).symm))

theorem branch_list_complete {L : Level → Option (Branch T)} {f : X → ℕ}
    (hf : Separates T (Residual L) f) (B : Branch T) : ∃ i, L i = some B := by
  classical
  by_contra! miss
  have dis : ∀ i, ∃ j, ∀ C, L i = some C → C.node j ≠ B.node j := by
    intro i
    cases e : L i with
    | none => exact ⟨i, by simp⟩
    | some C =>
      have h : ¬ ∀ j, C.node j = B.node j := fun H =>
        miss i (by rw [e, Branch.ext (funext H)])
      obtain ⟨j,hj⟩ := not_forall.mp h
      refine ⟨j, ?_⟩
      intro D hD
      cases hD
      exact hj
  choose g hg using dis
  let A := range B.node ∩ Residual L
  have count : A.Countable :=
    separated_chain_countable hf inter_subset_right
      (fun _ _ hx hy => branch_range_chain B hx.1 hy.1)
  obtain ⟨δ,hδ,fixδ⟩ := closure_point g (count.image T.ht)
  have mem : B.node δ ∈ A := by
    refine ⟨mem_range_self _, ?_⟩
    change ∀ i < T.ht (B.node δ), ∀ C, L i = some C → C.node (T.ht (B.node δ)) ≠ B.node δ
    rw [B.height]
    exact fun i hi C hC => persist_disagreement (hg i C hC) (fixδ i hi).le
  exact lt_irrefl δ (hδ _ ⟨B.node δ,mem,B.height δ⟩)

theorem branch_bound (h : Certificate T) : #(Branch T) ≤ ℵ₁ := by
  classical
  obtain ⟨L,f,hf⟩ := h
  choose g hg using branch_list_complete hf
  have inj : Function.Injective g := by
    intro B C he
    exact Option.some.inj ((hg B).symm.trans ((congrArg L he).trans (hg C)))
  rw [← level_card]
  exact Cardinal.mk_le_of_injective inj

theorem height_injective_on_chain {A : Set X} (hc : Chain T A) : InjOn T.ht A := by
  intro x hx y hy he
  rcases hc hx hy with h|h
  · exact T.unique h (T.refl y) he
  · exact T.unique (T.refl x) h he

/-- An uncountable chain extends canonically to a branch through every level. -/
theorem chain_to_branch {A : Set X} (hc : Chain T A) (hu : ¬ A.Countable) :
    ∃ B : Branch T, ∀ x ∈ A, B.node (T.ht x) = x := by
  classical
  have cofinal : ∀ i, ∃ x ∈ A, i ≤ T.ht x := by
    intro i
    by_contra! H
    have hm : MapsTo T.ht A (Iio i) := fun _ hx => H _ hx
    exact hu (hm.countable_of_injOn (height_injective_on_chain hc) (initial_countable i))
  choose a ha hgt using cofinal
  choose b hb he using fun i => T.pred (a i) i (hgt i)
  have ch : ∀ ⦃i j⦄, i ≤ j → T.rel (b i) (b j) := by
    intro i j hij
    have hij' : T.ht (b i) ≤ T.ht (b j) := by rw [he, he]; exact hij
    rcases hc (ha i) (ha j) with h|h
    · exact unique_below (T.trans (hb i) h) (hb j) hij'
    · exact unique_below (hb i) (T.trans (hb j) h) hij'
  refine ⟨⟨b, he, fun h => ch h⟩, ?_⟩
  intro x hx
  rcases hc (ha (T.ht x)) hx with h|h
  · exact T.unique (T.trans (hb _) h) (T.refl x) (he _)
  · exact T.unique (hb _) h (he _)

/-- Thus listing all branches makes the residual tree eligible for specialization. -/
theorem residual_chain_countable {L : Level → Option (Branch T)}
    (hL : ∀ B, ∃ i, L i = some B) {A : Set X} (hs : A ⊆ Residual L)
    (hc : Chain T A) : A.Countable := by
  by_contra hu
  obtain ⟨B,hB⟩ := chain_to_branch hc hu
  obtain ⟨i,hi⟩ := hL B
  have hm : MapsTo T.ht A (Iic i) := by
    intro x hx
    exact le_of_not_gt fun h => hs hx i h B hi (hB x hx)
  exact hu (hm.countable_of_injOn (height_injective_on_chain hc) (segment_countable i))

end Moore.Branches
