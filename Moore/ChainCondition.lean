import Continuum.Delta

/-!
# Top-level chain condition from the power bound

This generalizes the maximal-family proof in Continuum.Delta to a regular
limit target θ. A family of size strictly less than θ stays small after
unions indexed by a set of size strictly less than θ. The root enumeration
uses just the hypothesis ρ ^ ℵ₀ < θ for all ρ < θ.
-/

namespace Moore.ChainCondition
open Cardinal Set Continuum.Delta

variable {V I X : Type} {τ θ : Cardinal.{0}}

theorem small_union (hreg : θ.IsRegular) {f : X → Set V} (size : #X < θ)
    (small : ∀ x, #(f x) < θ) : #(⋃ x, f x) < θ :=
  mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hreg size small)

/-- Adapted from Continuum.Delta.successor_roots, with a strict bound. -/
theorem countable_roots (hreg : θ.IsRegular)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ) (u : Set V) (hu : #u < θ) :
    #(Roots ℵ₁ u) < θ := by
  have reps (r : Roots ℵ₁ u) :
      ∃ f : ℕ → Option u,
        ∀ v, v ∈ r.val ↔ ∃ j x, f j = some x ∧ x.val = v := by
    have le : #r.val ≤ #ℕ := by
      rw [mk_nat]
      exact lt_aleph_one_iff.mp r.property.2
    obtain ⟨e⟩ := (le_def _ _).mp le
    let g (x : r.val) : Option u := some ⟨x.val, r.property.1 x.property⟩
    let f := Function.extend e g (fun _ => none)
    refine ⟨f, fun v => ?_⟩
    constructor
    · intro hv
      let x : r.val := ⟨v,hv⟩
      exact ⟨e x, ⟨v, r.property.1 hv⟩, e.injective.extend_apply g _ x, rfl⟩
    · rintro ⟨j, x, hj, rfl⟩
      by_cases he : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := he
        unfold f at hj
        rw [e.injective.extend_apply] at hj
        have hx : (⟨i.val, r.property.1 i.property⟩ : u) = x := Option.some.inj hj
        rw [← hx]
        exact i.property
      · unfold f at hj
        rw [Function.extend_apply' _ _ _ he] at hj
        contradiction
  choose f hf using reps
  have inj : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    ext v
    rw [hf r, hf s, he]
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat, mk_option]
  exact hpow _ (add_lt_of_lt hreg.aleph0_le hu (one_lt_aleph0.trans_le hreg.aleph0_le))

/-- Adapted from Continuum.Delta.large_system_at. A strict bound for
all stages replaces the assumption of a uniform predecessor cardinal. -/
theorem regular_system (hreg : θ.IsRegular) (reg : τ.IsRegular) (le : τ < θ)
    (few : ∀ u : Set V, #u < θ → #(Roots τ u) < θ)
    (s : I → Set V) (big : θ ≤ #I) (small : ∀ i, #(s i) < τ) :
    ∃ r t, System s r t ∧ θ ≤ #t := by
  choose pick valid saturated using maximal_system s
  by_contra! bad
  have size (r) : #(pick r) < θ := bad r (pick r) (valid r)
  let J := τ.ord.ToType
  have js : #J < θ := (mk_ord_toType τ).trans_lt le
  let body (k : J) (a : ∀ j : J, j < k → Set I) : Set I :=
    let old := ⋃ j : {i // i < k}, a j.val j.property
    let seen := ⋃ j : old, s j.val
    ⋃ r : Roots τ seen, pick r.val
  let A := wellFounded_lt.fix (C := fun _ => Set I) body
  let U (k) := ⋃ j : A k, s j.val
  have eq (k : J) : A k = ⋃ r : Roots τ (⋃ j : {i // i < k}, U j.val), pick r.val := by
    have h : (⋃ j : (⋃ i : {i // i < k}, A i.val), s j.val) =
        ⋃ i : {i // i < k}, U i.val := by
      ext v
      simp only [U, mem_iUnion, Subtype.exists]
      grind
    conv => lhs; unfold A; rw [WellFounded.fix_eq]
    unfold body
    dsimp only
    unfold A at h
    rw [h]
  have bound (k : J) : #(A k) < θ := by
    refine wellFounded_lt.induction (C := fun x : J => #(A x) < θ) k ?_
    intro k ih
    rw [eq]
    refine small_union hreg (few _ ?_) (fun r => size r.val)
    refine small_union hreg ((mk_subtype_le _).trans_lt js) ?_
    intro j
    exact small_union hreg (ih _ j.property) (fun i => (small i.val).le.trans_lt le)
  have notall : ¬ ∀ i, i ∈ ⋃ k, A k := by
    intro h
    have hb := small_union hreg js bound
    rw [Set.eq_univ_of_forall h, mk_univ] at hb
    exact big.not_gt hb
  obtain ⟨i, hi⟩ := not_forall.mp notall
  let r := s i ∩ ⋃ k, U k
  have rs : #r < τ := lt_of_le_of_lt (mk_le_mk_of_subset inter_subset_left) (small i)
  obtain ⟨k, hk⟩ := bounded_stage reg U rs inter_subset_right
  have incl : pick r ⊆ A k := by
    rw [eq]
    exact subset_iUnion (fun r' : Roots τ (⋃ j : {i // i < k}, U j.val) =>
      pick r'.val) ⟨r, hk, rs⟩
  apply hi
  apply mem_iUnion.mpr
  refine ⟨k, incl (saturated r i inter_subset_left ?_)⟩
  intro j hj v hv
  exact ⟨hv.1, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨j, incl hj⟩, hv.2⟩⟩⟩


theorem countable_system (hreg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (s : I → Set V) (big : θ ≤ #I) (small : ∀ i, #(s i) ≤ ℵ₀) :
    ∃ r t, System s r t ∧ θ ≤ #t :=
  regular_system hreg isRegular_aleph_one hθ (countable_roots hreg hpow) s big
    (fun i => lt_aleph_one_iff.mpr (small i))


/-- Thin the original indexed family and bound its common root by a single
ordinal below θ. Supports may be repeated and may contain θ as a vacuous
comparison level. -/
theorem bounded_overlap (hreg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ) (big : θ ≤ #I)
    (s : I → Set Ordinal.{0}) (small : ∀ i, (s i).Countable) :
    ∃ β < θ.ord, ∃ t : Set I, θ ≤ #t ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      ∀ k ∈ s i ∩ s j, k < θ.ord → k ≤ β := by
  let J := θ.ord.ToType
  let level : J → Ordinal.{0} := fun x => (Ordinal.ToType.mk.symm x).val
  have inj : Function.Injective level :=
    Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective
  let ss := fun i => level ⁻¹' s i
  have small' (i) : #(ss i) ≤ ℵ₀ :=
    mk_le_aleph0_iff.mpr ((small i).preimage inj)
  obtain ⟨r,t,hs,ht⟩ := countable_system hreg hθ hpow ss big small'
  have ne : Nonempty t := mk_ne_zero_iff.mp
    (lt_of_lt_of_le (aleph0_pos.trans (aleph0_lt_aleph_one.trans hθ)) ht).ne'
  obtain ⟨i,hi⟩ := ne
  have hr : #r < θ :=
    ((mk_le_mk_of_subset (hs.1 i hi)).trans (small' i)).trans_lt (aleph0_lt_aleph_one.trans hθ)
  have nr : ¬ IsCofinal r := by
    intro h
    have le := Order.cof_le h
    rw [Ordinal.cof_toType, hreg.cof_ord] at le
    exact hr.not_ge le
  unfold IsCofinal at nr
  push Not at nr
  obtain ⟨b,hb⟩ := nr
  refine ⟨level b, (Ordinal.ToType.mk.symm b).property, t, ht, ?_⟩
  intro i hi j hj hne k hk hkθ
  let a : J := Ordinal.ToType.mk ⟨k,hkθ⟩
  have hka : level a = k := by simp [level,a]
  have hin : a ∈ ss i ∩ ss j := by
    change level a ∈ s i ∧ level a ∈ s j
    rw [hka]
    exact hk
  have lt := hb a (hs.2 i hi j hj hne hin)
  rw [← hka]
  exact (Ordinal.ToType.mk.symm.strictMono lt).le

/-- A prefix chain condition plus amalgamation above a disjoint tail
gives the chain condition at the top. The index type of a family
has no injectivity requirement. -/
theorem top_cc {P : Type*} (hreg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (s : P → Set Ordinal.{0}) (small : ∀ p, (s p).Countable)
    (prefixCompat : Ordinal.{0} → P → P → Prop) (compatible : P → P → Prop)
    (prefixCC : ∀ β < θ.ord, ∀ (J : Type), θ ≤ #J → ∀ a : J → P,
      ∃ i j, i ≠ j ∧ prefixCompat β (a i) (a j))
    (paste : ∀ β < θ.ord, ∀ p q, prefixCompat β p q →
      (∀ k ∈ s p ∩ s q, k < θ.ord → k ≤ β) → compatible p q)
    (big : θ ≤ #I) (a : I → P) :
    ∃ i j, i ≠ j ∧ compatible (a i) (a j) := by
  obtain ⟨β,hβ,t,ht,hroot⟩ :=
    bounded_overlap hreg hθ hpow big (fun i => s (a i)) (fun i => small (a i))
  obtain ⟨i,j,hij,hc⟩ := prefixCC β hβ t ht (fun k => a k.val)
  have hne : i.val ≠ j.val := fun eq => hij (Subtype.ext eq)
  exact ⟨i.val,j.val,hne,paste β hβ (a i.val) (a j.val) hc
    (hroot i.val i.property j.val j.property hne)⟩

end Moore.ChainCondition
