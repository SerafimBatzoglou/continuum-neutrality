import Moore.CommonPreparation

/-!
# Arithmetic at the two-valued interpretation

These lemmas identify what the preparation's graph-name clauses mean
over the trivial order. They do not transfer assertions from a forcing
extension to its ground.
-/

namespace Moore.Common
open Cardinal Continuum StationaryName Value
open Moore.Iteration.Ground (K Prepared Retained SmallPowers FunctionList)
open Moore.Iteration.Ground.Add (Diamond Separate)

variable {θ κ μ : K}

theorem regular_unit (inf : ℵ₀ ≤ κ) (h : RegularIn κ Unit) : κ.IsRegular := by
  refine ⟨inf,?_⟩
  by_contra! lt
  obtain ⟨C,co,e⟩ := Order.exists_cof_eq (Index κ)
  rw [Ordinal.cof_toType] at e
  obtain ⟨g⟩ : Nonempty (Index (#C) ≃ C) := Cardinal.eq.mp (mk_ord_toType _)
  let f (i : Index (#C)) (j : Index κ) := Value.const Unit (j = (g i).val)
  apply h _ (ord_lt_ord.mpr (e.trans_lt lt)) () f
  · intro i
    exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,(g i).val,rfl⟩
  · intro q _ i j k hj hk
    exact Eq.trans hj (Eq.symm hk)
  intro j
  obtain ⟨k,hk,le⟩ := co j
  let a : C := ⟨k,hk⟩
  refine (some_at ..).mpr fun q _ => ⟨q,le_rfl,g.symm a,(some_at ..).mpr ?_⟩
  intro r _
  exact ⟨r,le_rfl,⟨k,le⟩,congrArg Subtype.val (g.apply_symm_apply a).symm⟩

theorem prepared_unit (r : Retained Unit θ) : Prepared θ := by
  refine ⟨regular_unit (aleph0_lt_aleph_one.trans r.large).le r.regular,r.large,r.limit,?_⟩
  intro ρ lt
  obtain ⟨X,small,read,cov⟩ := r.powers ρ lt
  have onto : Function.Surjective read := by
    intro g
    obtain ⟨q,_,j,h⟩ := cov (fun i a => Value.const Unit (a = g i)) ()
      (fun i => (some_at ..).mpr fun t _ => ⟨t,le_rfl,g i,rfl⟩)
    exact ⟨j,funext fun i => h i⟩
  have b := (mk_le_of_surjective onto).trans_lt small
  rwa [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_nat] at b

theorem functions_unit (h : FunctionList Unit θ κ) (ρ : K) (lt : ρ < θ) :
    κ ^ ρ ≤ κ := by
  obtain ⟨Z,small,read,cov⟩ := h ρ lt
  have repr (g : Index ρ → Index κ) :
      ∃ z, ∀ i x, (read z i x).atCond () ↔ x = g i := by
    obtain ⟨z,hz⟩ := cov (fun i x => Value.const Unit (x = g i)) ()
      (fun _ _ _ _ _ hx hy => Eq.trans hx (Eq.symm hy))
    exact ⟨z,fun i x => hz i x () le_rfl⟩
  choose code eq using repr
  have inj : Function.Injective code := by
    intro f g e
    funext i
    exact (eq g i _).mp (e ▸ (eq f i _).mpr rfl)
  have b := (mk_le_of_injective inj).trans small
  rwa [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType] at b

theorem enumerates_unit (h : Preparation.Enumerates Unit μ κ) : 2 ^ μ ≤ κ := by
  obtain ⟨F,cov⟩ := h
  let S (i : Index κ) := {j | (F i j).atCond ()}
  have onto : Function.Surjective S := by
    intro X
    obtain ⟨_,_,i,e⟩ := cov (fun j => Value.const Unit (j ∈ X)) ()
    exact ⟨i,Set.ext fun j => e j () le_rfl⟩
  have b := mk_le_of_surjective onto
  rwa [mk_set,mk_ord_toType,mk_ord_toType] at b

theorem separate_unit (h : Separate Unit κ) : κ ≤ 2 ^ (ℵ₁ : K) := by
  obtain ⟨F,apart⟩ := h
  let S (i : Index κ) := {j | (F i j).atCond ()}
  have inj : Function.Injective S := by
    intro i j e
    by_contra ne
    obtain ⟨_,_,k,u,v⟩ := apart () i j ne
    exact v () le_rfl (show k ∈ S j from e ▸ (show k ∈ S i from u))
  have b := mk_le_of_injective inj
  rwa [mk_set,mk_ord_toType,mk_ord_toType] at b

/-- Together with θ < κ, these supply the arithmetic premises of
`Moore.PathFamily.diamond_recipe` in a world where they hold. -/
theorem second_unit (r : Retained Unit θ) (l : FunctionList Unit θ κ)
    (d : Diamond Unit) (up : Preparation.Enumerates Unit ℵ₁ κ) (low : Separate Unit κ) :
    Prepared θ ∧ PathFamily.Diamond ∧ 2 ^ (ℵ₁ : K) = κ ∧ ∀ ρ < θ, κ ^ ρ ≤ κ :=
  ⟨prepared_unit r,diamond_unit.mp d,(enumerates_unit up).antisymm (separate_unit low),
    functions_unit l⟩

/-- The arithmetic premises of the first forcing, with no tree
preservation claim. -/
theorem first_unit (lt : ℵ_ 2 < κ) (r : RegularIn κ Unit)
    (l : FunctionList Unit (ℵ_ 2) κ) : κ.IsRegular ∧ κ ^ ℵ₁ = κ := by
  have le : (ℵ₁ : K) < ℵ_ 2 := aleph_lt_aleph.mpr one_lt_two
  exact ⟨regular_unit ((aleph0_le_aleph _).trans lt.le) r,
    (functions_unit l _ le).antisymm (self_le_power _ (one_lt_aleph0.trans aleph0_lt_aleph_one).le)⟩

end Moore.Common
