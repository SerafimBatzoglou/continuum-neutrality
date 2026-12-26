import Moore.CommonCardinal
import Continuum.AllShortPowers

/-!
# Cardinal arithmetic in the Boolean models of the two preparations

These are comparisons in the set-valued interpretation. The bound on
short powers treats the length as an arbitrary member of the checked
ordinal θ. A single comparison works for all shorter lengths.
-/

namespace Moore.Common
open scoped Flypitch bSet
open Cardinal Continuum Value SmallName SmallName.Internal Preparation.Batch
open Moore.Iteration.Ground (K FunctionList)
noncomputable section

variable {P : Type} [Preorder P] [Nonempty P] {θ κ μ : K}

def sameSize (x y : Obj P) : Value P := Internal.compare x y ⊓ Internal.compare y x

def powerSetSize (P : Type) [Preorder P] [Nonempty P] (μ κ : K) : Value P :=
  sameSize (bSet.bv_powerset (ground P μ.ord)) (ground P κ.ord)

private theorem check_lower (bound : κ ≤ 2 ^ μ) :
    Internal.compare (ground P κ.ord) (bSet.bv_powerset (ground P μ.ord)) = ⊤ := by
  have le : #(Index κ) ≤ #(Set (Index μ)) := by
    rw [mk_set,mk_ord_toType,mk_ord_toType]
    exact bound
  obtain ⟨e⟩ := le
  let A := Coordinates.ord P μ.ord
  let g (i : Index κ) (a : Index μ) := Value.const P (a ∈ e i)
  let B (i : Index κ) := A.write (g i)
  have mem (i a p) : (A.point a ∈ᴮ B i).atCond p ↔ a ∈ e i := by
    change (A.trace (A.write (g i)) a).atCond p ↔ _
    rw [A.trace_write]
    rfl
  rw [slots,slots]
  apply compare_lower _ _ B (fun i => A.power (g i))
  intro i j p h
  apply e.injective
  ext a
  rw [← mem i a p,← mem j a p]
  exact ⟨mem_subst (eq_refl _ _) h,mem_subst (eq_refl _ _) (eq_flip h)⟩

theorem ch_value (up : Preparation.Enumerates P ℵ₀ ℵ₁) :
    powerSetSize P ℵ₀ ℵ₁ = ⊤ :=
  inf_eq_top_iff.mpr ⟨compare_upper up,check_lower (aleph_one_le_iff.mpr (cantor _))⟩

theorem paths_value (up : Preparation.Enumerates P ℵ₁ κ)
    (low : Moore.Iteration.Ground.Add.Separate P κ) : powerSetSize P ℵ₁ κ = ⊤ := by
  refine inf_eq_top_iff.mpr ⟨compare_upper up,?_⟩
  obtain ⟨F,apart⟩ := low
  let A := Coordinates.ord P (ℵ₁ : K).ord
  let B (i : Index κ) := A.write (F i)
  have mem (i a) : (A.point a ∈ᴮ B i) = F i a := by
    change A.trace (A.write (F i)) a = _
    rw [A.trace_write]
  rw [slots,slots]
  apply compare_lower _ _ B (fun i => A.power (F i))
  intro i j p h
  by_contra ne
  obtain ⟨q,l,n,u,v⟩ := apart p i j ne
  rw [← mem i n] at u
  rw [← mem j n] at v
  exact v q le_rfl (mem_subst (eq_refl _ _) (Value.down _ l h) u)

def short (P : Type) [Preorder P] [Nonempty P] (θ κ : K) : Obj P :=
  bSet.bv_union (family (fun i : Index θ => bSet.functions (slot P i) (ground P κ.ord)))

theorem short_mem {x : Obj P} {p : P} :
    (x ∈ᴮ short P θ κ).atCond p ↔
      (⨆ i : Index θ, x ∈ᴮ bSet.functions (slot P i) (ground P κ.ord)).atCond p := by
  rw [short,← le_cone,bSet.mem_bv_union_iff,le_cone,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,y,m,g⟩ := h q l
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r le_rfl
    exact ⟨s,k.trans d,i,mem_subst (eq_refl _ _) e (Value.down _ k g)⟩
  · intro h q l
    obtain ⟨r,d,i,g⟩ := h q l
    exact ⟨r,d,_,family_entry _ i _,g⟩

theorem short_eq (x : Obj P) :
    x ∈ᴮ short P θ κ =
      ⨆ a : Obj P, a ∈ᴮ ground P θ.ord ⊓ x ∈ᴮ bSet.functions a (ground P κ.ord) := by
  apply Value.ext
  intro p
  rw [short_mem,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,i,g⟩ := h q l
    exact ⟨r,d,slot P i,mem_lt i.toOrd.property _,g⟩
  · intro h q l
    obtain ⟨r,d,y,m,g⟩ := h q l
    rw [slots] at m
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨s,k.trans d,i,?_⟩
    rw [← le_cone,bSet.mem_functions_iff,le_cone]
    rw [← le_cone,bSet.mem_functions_iff,le_cone] at g
    exact le_cone.mp (bSet.bv_rw'' (ϕ := fun a => bSet.is_function a (ground P κ.ord) x)
      (le_cone.mpr e) (le_cone.mpr (Value.down _ k g)) bSet.B_ext_is_function_left)

private theorem each_cover (l : FunctionList P θ κ) (a : Ordinal.{0}) (lt : a < θ.ord) :
    ∃ Z : Type, #Z ≤ κ ∧ ∃ F : Z → Obj P,
      ∀ x p, (x ∈ᴮ bSet.functions (ground P a) (ground P κ.ord)).atCond p →
        ∃ z, (x =ᴮ F z).atCond p := by
  obtain ⟨Z,small,read,cov⟩ := l a.card (lt_ord.mp lt)
  obtain ⟨e⟩ : Nonempty (a.ToType ≃ Index a.card) :=
    Cardinal.eq.mp ((mk_toType a).trans (mk_ord_toType _).symm)
  let A := Coordinates.ord P a
  let B := Coordinates.ord P κ.ord
  let F (z : Z) := (A.prod B).write (fun u => read z (e u.1) u.2)
  refine ⟨Z,small,F,?_⟩
  intro x p h
  rw [ground_eq,ground_eq] at h
  obtain ⟨sub,fn⟩ := trace_function A B h
  obtain ⟨z,hz⟩ := cov (fun i j => (A.prod B).trace x (e.symm i,j)) p
    (fun q le i => fn.single q le (e.symm i))
  refine ⟨z,(A.prod B).reconstruct _ sub ?_⟩
  intro u
  simpa only [e.symm_apply_apply,Coordinates.trace,Prod.mk.eta] using hz (e u.1) u.2

private theorem covered {x : Obj P} {Z : Type} (F : Z → Obj P) (small : #Z ≤ κ)
    (all : ∀ y p, (y ∈ᴮ x).atCond p → (y ∈ᴮ family F).atCond p) :
    Internal.compare x (ground P κ.ord) = ⊤ := by
  apply top_unique
  intro p _
  obtain ⟨f,hf⟩ := family_cover F small p
  apply le_cone.mp
  apply le_iSup_of_le f
  rw [le_cone,cover_iff]
  exact ⟨fun y q l m => hf.1 y q l (all _ _ m),
    fun y z i q l m u => hf.2 y z i q l (all _ _ m) (all _ _ u)⟩

theorem short_upper (inf : ℵ₀ ≤ θ) (le : θ ≤ κ) (l : FunctionList P θ κ) :
    Internal.compare (short P θ κ) (ground P κ.ord) = ⊤ := by
  choose Z size F covers using fun i : Index θ => each_cover l i.toOrd.val i.toOrd.property
  have bound : #(Σ i, Z i) ≤ κ := by
    rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => κ) size).trans
    rw [sum_const,lift_id,lift_id,mk_ord_toType]
    exact mul_le_of_le (inf.trans le) le le_rfl
  apply covered (fun t : Σ i, Z i => F t.1 t.2) bound
  intro x p m
  apply (family_mem ..).mpr
  intro q d
  obtain ⟨r,k,i,h⟩ := (some_at ..).mp (short_mem.mp m) q d
  obtain ⟨z,e⟩ := covers i x r h
  exact ⟨r,k,⟨i,z⟩,e⟩

theorem length_lower (a : Ordinal.{0}) (lt : a < θ.ord) (nz : a ≠ 0) :
    Internal.compare (ground P κ.ord) (short P θ κ) = ⊤ := by
  have sub (p : P) :
      (bSet.functions (ground P a) (ground P κ.ord) ⊆ᴮ short P θ κ).atCond p := by
    rw [bSet.subset_unfold',all_at]
    intro x
    apply (imp_at ..).mpr
    intro q _ m
    rw [short_eq]
    exact (some_at ..).mpr fun r d => ⟨r,le_rfl,ground P a,mem_lt lt r,Value.down _ d m⟩
  apply top_unique
  intro p _
  have h : (Internal.compare (ground P κ.ord)
      (bSet.functions (ground P a) (ground P κ.ord))).atCond p := by
    rw [constant_bound a nz]
    trivial
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,f,t⟩ := (some_at ..).mp h q l
  obtain ⟨g,v⟩ := FiniteHeight.Template.Boolean.inj_larger t (sub r)
  exact ⟨r,k,g,v⟩

theorem short_value (inf : ℵ₀ ≤ θ) (le : θ ≤ κ) (l : FunctionList P θ κ) :
    sameSize (short P θ κ) (ground P κ.ord) = ⊤ := by
  have lt : 1 < θ.ord := lt_ord.mpr (by simpa using one_lt_aleph0.trans_le inf)
  exact inf_eq_top_iff.mpr ⟨short_upper inf le l,length_lower 1 lt one_ne_zero⟩

theorem length_value (l : FunctionList P θ κ) (a : Ordinal.{0}) (lt : a < θ.ord)
    (nz : a ≠ 0) :
    sameSize (bSet.functions (ground P a) (ground P κ.ord)) (ground P κ.ord) = ⊤ := by
  obtain ⟨Z,small,F,cov⟩ := each_cover l a lt
  refine inf_eq_top_iff.mpr ⟨covered F small ?_,constant_bound a nz⟩
  intro x p m
  obtain ⟨z,e⟩ := cov x p m
  exact (family_mem ..).mpr fun q le => ⟨q,le_rfl,z,Value.down _ le e⟩

end
end Moore.Common
