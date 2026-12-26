import Moore.Branches
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite specializing conditions have the countable chain condition

The domain tree can have arbitrary width. We thin a family of tuples until
each slot is constant or has countable fibers. An ultrafilter extending the
cocountable filter then detects a branch if there is an uncountable antichain.
-/

namespace Moore.Wide

open Moore.Branches Set Filter Cardinal
open scoped Filter

variable {X : Type} {T : Tree X} {A : Set X}

/-- A conflict between two entries of a partial specializing map. -/
def Clash (T : Tree X) (u v : X × ℕ) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
  (u.1 ≠ v.1 ∧ u.2 = v.2 ∧ (T.rel u.1 v.1 ∨ T.rel v.1 u.1))

theorem Clash.symm {u v : X × ℕ} (h : Clash T u v) : Clash T v u := by
  rcases h with ⟨he,hc⟩ | ⟨he,hc,h⟩
  · exact Or.inl ⟨he.symm, hc.symm⟩
  · exact Or.inr ⟨he.symm, hc.symm, h.symm⟩

/-- Finite graph of a partial function to ℕ separating comparable points. -/
def Valid (T : Tree X) (A : Set X) (p : Finset (X × ℕ)) : Prop :=
  (∀ u ∈ p, u.1 ∈ A) ∧ ∀ u ∈ p, ∀ v ∈ p, ¬Clash T u v

def Compatible (T : Tree X) (A : Set X) (p q : Finset (X × ℕ)) : Prop :=
  ∃ r, Valid T A r ∧ p ⊆ r ∧ q ⊆ r

theorem clash_of_incompatible {p q : Finset (X × ℕ)}
    (hp : Valid T A p) (hq : Valid T A q) (h : ¬Compatible T A p q) :
    ∃ u ∈ p, ∃ v ∈ q, Clash T u v := by
  classical
  by_contra! hno
  apply h
  refine ⟨p ∪ q, ⟨?_, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  · intro u hu
    exact (Finset.mem_union.mp hu).elim (hp.1 u) (hq.1 u)
  intro u hu v hv hc
  rcases Finset.mem_union.mp hu with hup|huq <;> rcases Finset.mem_union.mp hv with hvp|hvq
  · exact hp.2 u hup v hvp hc
  · exact hno u hup v hvq hc
  · exact hno v hvp u huq hc.symm
  · exact hq.2 u huq v hvq hc

private def Rare {I E : Type} (S : Set I) (f : I → E) : Prop :=
  ∀ Y : Set E, Y.Countable → {i | i ∈ S ∧ f i ∈ Y}.Countable

private theorem thin_tuple {I J E : Type} [Uncountable I] (a : I → J → E)
    (K : Finset J) : ∃ S : Set I, ¬ S.Countable ∧ ∀ k ∈ K,
    (∀ i ∈ S, ∀ j ∈ S, a i k = a j k) ∨ Rare S (fun i => a i k) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨univ, not_countable_univ, by simp⟩
  | @insert k K _ ih =>
    obtain ⟨S, hS, hg⟩ := ih
    by_cases h : ∀ y, {i | i ∈ S ∧ a i k = y}.Countable
    · refine ⟨S,hS,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hmem
      · right
        intro Y hY
        have H : (⋃ y ∈ Y, {i | i ∈ S ∧ a i l = y}).Countable :=
          hY.biUnion fun y _ => h y
        apply H.mono
        intro i hi
        simp only [mem_iUnion, mem_ofPred_eq]
        exact ⟨a i l, hi.2, hi.1, rfl⟩
      · exact hg l hmem
    obtain ⟨y,hy⟩ := not_forall.mp h
    refine ⟨_,hy,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hmem
    · exact Or.inl fun _ hi _ hj => hi.2.trans hj.2.symm
    rcases hg l hmem with ho|hr
    · exact Or.inl fun i hi j hj => ho i hi.1 j hj.1
    · right
      intro Y hY
      apply (hr Y hY).mono
      intro i hi
      exact ⟨hi.1.1,hi.2⟩

theorem predecessor_countable (T : Tree X) (x : X) : {y | T.rel y x}.Countable := by
  have hm : MapsTo T.ht {y | T.rel y x} (Iic (T.ht x)) := fun _ hy => T.mono hy
  exact hm.countable_of_injOn (fun _ hy _ hz => T.unique hy hz) (segment_countable _)

/-- A finite number of slots cannot code an uncountable antichain. -/
private theorem tuple_impossible {I : Type} [Uncountable I] {n : ℕ}
    (hT : ∀ Y ⊆ A, Chain T Y → Y.Countable) (a : I → Fin n → X × ℕ)
    (ha : ∀ i k, (a i k).1 ∈ A)
    (hvalid : ∀ i k j, ¬ Clash T (a i k) (a i j))
    (hbad : ∀ i l, i ≠ l → ∃ k j, Clash T (a i k) (a l j)) : False := by
  classical
  obtain ⟨S, hS, hs⟩ := thin_tuple a Finset.univ
  have good := fun k => hs k (Finset.mem_univ _)
  let F : Filter I := cocountable ⊓ 𝓟 S
  have hne : F.NeBot := by
    apply cocardinal_inf_principal_neBot_iff.mpr
    rw [aleph_one_le_iff, ← not_le, le_aleph0_iff_set_countable]
    exact hS
  let U := Ultrafilter.of F
  have hU : (U : Filter I) ≤ cocountable := le_trans (Ultrafilter.of_le F) inf_le_left
  have uS : ∀ᶠ i in U, i ∈ S :=
    (eventually_mem_principal S).filter_mono (le_trans (Ultrafilter.of_le F) inf_le_right)
  let Z (j : Fin n) := {x | x ∈ A ∧ ∀ᶠ l in U, T.rel x (a l j).1}
  have hZ (j : Fin n) : (Z j).Countable := by
    apply hT (Z j) (fun _ hx => hx.1)
    intro x y hx hy
    obtain ⟨l, hx', hy'⟩ := (hx.2.and hy.2).exists
    rcases le_total (T.ht x) (T.ht y) with h|h
    · exact Or.inl (unique_below hx' hy' h)
    · exact Or.inr (unique_below hy' hx' h)
  let Y := (⋃ j, Z j) ×ˢ (univ : Set ℕ)
  have hY : Y.Countable := (countable_iUnion hZ).prod countable_univ
  let D (k : Fin n) := {i | i ∈ S ∧ Rare S (fun l => a l k) ∧ a i k ∈ Y}
  have hD (k : Fin n) : (D k).Countable := by
    by_cases hr : Rare S (fun l => a l k)
    · apply (hr Y hY).mono
      intro i hi
      exact ⟨hi.1,hi.2.2⟩
    · exact countable_empty.mono fun i hi => (hr hi.2.1).elim
  apply hS
  apply (countable_iUnion hD).mono
  intro i hi
  have ev : ∀ᶠ l in U, ∃ k j, Clash T (a i k) (a l j) :=
    (eventually_cocardinal_ne (hreg := isRegular_aleph_one) i).filter_mono hU
      |>.mono fun l h => hbad i l h.symm
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp ev
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hk
  obtain ⟨l, hl, hcl⟩ := (uS.and hj).exists
  have rarek : Rare S (fun l => a l k) := by
    rcases good k with hc|hr
    · rw [hc i hi l hl] at hcl
      exact (hvalid l k j hcl).elim
    exact hr
  have rarej : Rare S (fun l => a l j) := by
    rcases good j with hc|hr
    · rw [hc l hl i hi] at hcl
      exact (hvalid i k j hcl).elim
    exact hr
  have down := rarej _ ((predecessor_countable T (a i k).1).prod (countable_univ (α := ℕ)))
  have avoid : ∀ᶠ l in U, ¬ T.rel (a l j).1 (a i k).1 := by
    have hd := eventually_cocardinal_notMem_of_card_lt (hreg := isRegular_aleph_one)
      (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr down))
    exact (uS.and (hd.filter_mono hU)).mono fun _ h rel => h.2 ⟨h.1,rel,mem_univ _⟩
  refine mem_iUnion.mpr ⟨k, hi, rarek, mem_iUnion.mpr ⟨j,ha i k, ?_⟩, mem_univ _⟩
  apply (hj.and avoid).mono
  intro m hm
  rcases hm.1 with ⟨he,_⟩ | ⟨_,_,h⟩
  · rw [he]
    exact T.refl _
  exact h.resolve_right hm.2

/-- The finite partial specialization poset is ccc on an arbitrary subset
of the tree containing no uncountable chain. -/
theorem specializing_ccc (hT : ∀ Y ⊆ A, Chain T Y → Y.Countable)
    (P : Set (Finset (X × ℕ))) (valid : ∀ p ∈ P, Valid T A p)
    (anti : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ Compatible T A p q) : P.Countable := by
  classical
  rw [← countable_coe_iff]
  apply Set.Countable.of_preimage_singleton (f := fun p : P => p.val.card)
  intro n
  let S := (fun p : P => p.val.card) ⁻¹' {n}
  change S.Countable
  by_contra hu
  have hu' : Uncountable S := not_countable_iff.mp (fun h => hu (countable_coe_iff.mp h))
  let p : S → Finset (X × ℕ) := fun i => i.val.val
  let e (i : S) : (p i) ≃ Fin n := Finset.equivFinOfCardEq i.property
  let a (i : S) (k : Fin n) := ((e i).symm k).val
  have mem (i : S) (k : Fin n) : a i k ∈ p i := ((e i).symm k).property
  have vp (i : S) : Valid T A (p i) := valid _ i.val.property
  apply tuple_impossible hT a (fun i k => (vp i).1 _ (mem i k))
    (fun i k j => (vp i).2 _ (mem i k) _ (mem i j))
  intro i l hil
  have hne : p i ≠ p l := fun he => hil (Subtype.ext (Subtype.ext he))
  have h := anti _ i.val.property _ l.val.property hne
  obtain ⟨u, hu, v, hv, hc⟩ := clash_of_incompatible (vp i) (vp l) h
  refine ⟨e i ⟨u,hu⟩, e l ⟨v,hv⟩, ?_⟩
  simpa only [a, Equiv.symm_apply_apply] using hc

theorem residual_specializing_ccc {L : Level → Option (Branch T)}
    (hL : ∀ B, ∃ i, L i = some B) (P : Set (Finset (X × ℕ)))
    (valid : ∀ p ∈ P, Valid T (Residual L) p)
    (anti : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬Compatible T (Residual L) p q) :
    P.Countable :=
  specializing_ccc (fun _ hs hc => residual_chain_countable hL hs hc) P valid anti

/-- Conversely, one fixed color on singleton domains detects every uncountable chain. -/
theorem specializing_ccc_iff : (∀ P : Set (Finset (X × ℕ)), (∀ p ∈ P, Valid T A p) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬Compatible T A p q) → P.Countable) ↔
    (∀ Y ⊆ A, Chain T Y → Y.Countable) := by
  refine ⟨?_,fun h => specializing_ccc h⟩
  intro h Y hY hc
  let e : X → Finset (X × ℕ) := fun x => {(x, 0)}
  have inj : Function.Injective e := by
    intro x y he
    exact congrArg Prod.fst (Finset.singleton_inj.mp he)
  apply countable_of_injective_of_countable_image inj.injOn
  apply h
  · rintro _ ⟨x,hx,rfl⟩
    simp [Valid, e, Clash, hY hx]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne ⟨r,hr,hrx,hry⟩
    exact hr.2 (x,0) (hrx (Finset.mem_singleton_self _)) (y,0)
      (hry (Finset.mem_singleton_self _)) (Or.inr ⟨fun hxy => hne (congrArg e hxy),rfl,hc hx hy⟩)

/-- Assigning a color to any prescribed node is dense. -/
theorem assignment_dense {p : Finset (X × ℕ)} (hp : Valid T A p) {x : X} (hx : x ∈ A) :
    ∃ q, Valid T A q ∧ p ⊆ q ∧ ∃ n, (x,n) ∈ q := by
  classical
  by_cases ex : ∃ n, (x,n) ∈ p
  · exact ⟨p,hp,Finset.Subset.refl _,ex⟩
  obtain ⟨n,hn⟩ := (p.finite_toSet.image Prod.snd).exists_notMem
  have safe (u : X × ℕ) (hu : u ∈ p) : ¬Clash T (x,n) u := by
    rintro (⟨he,_⟩ | ⟨_,he,_⟩)
    · apply ex
      change x = u.1 at he
      exact ⟨u.2, by rw [he]; exact hu⟩
    · exact hn ⟨u,hu,he.symm⟩
  refine ⟨insert (x,n) p, ⟨?_,?_⟩, Finset.subset_insert _ _, n, Finset.mem_insert_self _ _⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hx
    exact hp.1 _ hu
  · intro u hu v hv hc
    rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
    · simp [Clash] at hc
    · exact safe _ hv hc
    · exact safe _ hu hc.symm
    · exact hp.2 _ hu _ hv hc

/-- Pairwise compatibility and meeting the assignment requirements suffice.
In particular, this applies to a generic filter. -/
theorem separates_of_cover (G : Set (Finset (X × ℕ)))
    (linked : ∀ p ∈ G, ∀ q ∈ G, Compatible T A p q)
    (cover : ∀ x ∈ A, ∃ p ∈ G, ∃ n, (x,n) ∈ p) : ∃ f, Separates T A f := by
  classical
  have hcol : ∀ x, ∃ n, x ∈ A → ∃ p ∈ G, (x,n) ∈ p := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨p,hp,n,hn⟩ := cover x hx
      exact ⟨n, fun _ => ⟨p,hp,hn⟩⟩
    exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using hcol
  refine ⟨f, ?_⟩
  intro x y hx hy hxy he
  obtain ⟨p,hp,hxp⟩ := hf x hx
  obtain ⟨q,hq,hyq⟩ := hf y hy
  obtain ⟨r,hr,pr,qr⟩ := linked p hp q hq
  by_contra ne
  exact hr.2 _ (pr hxp) _ (qr hyq) (Or.inr ⟨ne,he,Or.inl hxy⟩)

theorem certificate_of_cover (L : Level → Option (Branch T)) (G : Set (Finset (X × ℕ)))
    (linked : ∀ p ∈ G, ∀ q ∈ G, Compatible T (Residual L) p q)
    (cover : ∀ x ∈ Residual L, ∃ p ∈ G, ∃ n, (x,n) ∈ p) : Certificate T :=
  ⟨L, separates_of_cover G linked cover⟩

end Moore.Wide
