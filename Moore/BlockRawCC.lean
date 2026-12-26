import Moore.BlockSignals
import Moore.BlockCC

/-!
Direct ground proof of the successor block chain condition at every
regular κ above ℵ₁. Thin supports and fix all root labels before applying
the prefix chain condition. The two labels are then united as finite graphs.
No interpretation of the scheduled words is needed at the thinning step.
-/
namespace Moore.Mixed.Block
open Set Cardinal Branches Traces
open Continuum (Cohen)
open Continuum.Delta
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q I X : Type} {A : Type u}
  {κ ρ : Cardinal.{0}}

namespace Raw

def support (r : Raw Idx V) : Set ((Idx × ℕ) ⊕ V) :=
  Sum.inl '' (sites r : Set (Idx × ℕ)) ∪ Sum.inr '' r.bits.supp

theorem fin (r : Raw Idx V) : r.support.Finite :=
  ((sites r).finite_toSet.image _).union (r.bits.fin.image _)

abbrev Mark := Finset (Bool × Level) × Finset ((Bool × Level) × ℕ) × Option Bool

def mark (r : Raw Idx V) : ((Idx × ℕ) ⊕ V) → Mark
  | .inl k => ((r.branch.filter (fun a => a.1 = k)).image Prod.snd,
      (r.color.filter (fun a => a.1.1 = k)).image (fun a => (a.1.2,a.2)),none)
  | .inr v => (∅,∅,r.bits.val v)

theorem branch_iff (r : Raw Idx V) (x : Tag Idx) :
    x.2 ∈ (r.mark (.inl x.1)).1 ↔ x ∈ r.branch := by
  simp only [mark,Finset.mem_image,Finset.mem_filter]
  exact ⟨fun ⟨y,⟨m,e⟩,f⟩ => (Prod.ext e f : y = x) ▸ m,fun h => ⟨x,⟨h,rfl⟩,rfl⟩⟩

theorem color_iff (r : Raw Idx V) (x : Entry Idx) :
    (x.1.2,x.2) ∈ (r.mark (.inl x.1.1)).2.1 ↔ x ∈ r.color := by
  simp only [mark,Finset.mem_image,Finset.mem_filter,Prod.mk.injEq]
  exact ⟨fun ⟨y,⟨m,e⟩,f,g⟩ => (Prod.ext (Prod.ext e f) g : y = x) ▸ m,
    fun h => ⟨x,⟨h,rfl⟩,rfl,rfl⟩⟩

def Agree (r s : Raw Idx V) : Prop :=
  ∀ a ∈ r.support ∩ s.support, r.mark a = s.mark a

theorem Agree.symm {r s : Raw Idx V} (a : r.Agree s) : s.Agree r :=
  fun k m => (a k ⟨m.2,m.1⟩).symm

theorem Agree.bits {r s : Raw Idx V} (a : r.Agree s) : Continuum.Compatible r.bits s.bits := by
  apply Cohen.compat
  intro v hv
  have e := a (.inr v) ⟨Or.inr ⟨v,hv.1,rfl⟩,Or.inr ⟨v,hv.2,rfl⟩⟩
  exact congrArg (fun m : Mark => m.2.2) e

theorem Agree.node {r s : Raw Idx V} (a : r.Agree s) {x y : Tag Idx}
    (hx : x ∈ r.branch) (hy : y ∈ s.branch) (e : x.1 = y.1) : x ∈ s.branch := by
  have ms {q : Raw Idx V} {z : Tag Idx} (m : z ∈ q.branch) : Sum.inl z.1 ∈ q.support :=
    Or.inl ⟨z.1,Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst m),rfl⟩
  rw [← s.branch_iff,← a _ ⟨ms hx,by rw [e]; exact ms hy⟩]
  exact (r.branch_iff x).mpr hx

theorem Agree.paint {r s : Raw Idx V} (a : r.Agree s) {x y : Entry Idx}
    (hx : x ∈ r.color) (hy : y ∈ s.color) (e : x.1.1 = y.1.1) : x ∈ s.color := by
  have ms {q : Raw Idx V} {z : Entry Idx} (m : z ∈ q.color) : Sum.inl z.1.1 ∈ q.support :=
    Or.inl ⟨z.1.1,Finset.mem_union_right _ (Finset.mem_image_of_mem (fun z => z.1.1) m),rfl⟩
  rw [← s.color_iff,← a _ ⟨ms hx,by rw [e]; exact ms hy⟩]
  exact (r.color_iff x).mpr hx

def join (r s : Raw Idx V) (b : Cohen V Bool) : Raw Idx V :=
  ⟨r.branch ∪ s.branch,r.color ∪ s.color,b⟩

theorem Agree.check {r s : Raw Idx V} (a : r.Agree s) {path : Idx → Branch T.tree}
    {vote} (hr : Check path vote r) (hs : Check path vote s) (b : Cohen V Bool) :
    Check path vote (join r s b) := by
  have same {x y} (bad : Conflict path x y) : x.1.1 = y.1.1 := by
    rcases bad with ⟨e,_⟩|⟨_,_,e|e⟩
    · exact congrArg Prod.fst e
    · exact e.1
    · exact e.1.symm
  constructor
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hr.branch _) (hs.branch _)
  · intro x hx y hy e
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with g|g
    · exact hr.unique _ h _ g e
    · exact hs.unique _ (a.node h g e) _ g e
    · exact hr.unique _ (a.symm.node h g e) _ g e
    · exact hs.unique _ h _ g e
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hr.color _) (hs.color _)
  · intro x hx y hy bad
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with g|g
    · exact hr.safe _ h _ g bad
    · exact hs.safe _ (a.paint h g (same bad)) _ g bad
    · exact hr.safe _ (a.symm.paint h g (same bad)) _ g bad
    · exact hs.safe _ h _ g bad

theorem extends_value {r s : Raw Idx V} (path : Idx → Branch T.tree)
    (nodes : r.branch ⊆ s.branch) (cols : r.color ⊆ s.color) (bits : s.bits ≤ r.bits) :
    value path s ≤ value path r :=
  ⟨fun _ ⟨m,x,h,e⟩ => ⟨m,x,nodes h,e⟩,cols,bits⟩

theorem finite_roots_lt (inf : ℵ₀ < κ) (u : Set X) (hu : #u < κ) :
    #(Continuum.Delta.Roots ℵ₀ u) < κ := by
  have ff (r : Continuum.Delta.Roots ℵ₀ u) : ((Subtype.val : u → X) ⁻¹' r.val).Finite :=
    (lt_aleph0_iff_set_finite.mp r.property.2).preimage Subtype.val_injective.injOn
  let f := fun r => (ff r).toFinset
  have inj : Function.Injective f := by
    intro r s he
    have eq (x : u) : x.val ∈ r.val ↔ x.val ∈ s.val := by
      change x ∈ Subtype.val ⁻¹' r.val ↔ x ∈ Subtype.val ⁻¹' s.val
      rw [← (ff r).mem_toFinset, ← (ff s).mem_toFinset]
      change x ∈ f r ↔ x ∈ f s
      rw [he]
    exact Subtype.ext (Set.ext fun x => ⟨fun h => (eq ⟨x,r.property.1 h⟩).mp h,
      fun h => (eq ⟨x,s.property.1 h⟩).mpr h⟩)
  exact (mk_le_of_injective inj).trans_lt
    ((mk_le_of_surjective List.toFinset_surjective).trans_lt
      ((mk_list_le_max _).trans_lt (max_lt inf hu)))

theorem mark_size (t : Set X) (fin : t.Finite) : #(t → Mark) ≤ ℵ₁ := by
  have inf := aleph0_lt_aleph_one.le
  have f {Y : Type} (le : #Y ≤ ℵ₁) : #(Finset Y) ≤ ℵ₁ :=
    (mk_le_of_surjective List.toFinset_surjective).trans
      ((mk_list_le_max _).trans (max_le inf le))
  have two : #Bool ≤ ℵ₁ := mk_le_aleph0.trans inf
  have h : #(Bool × Level) ≤ ℵ₁ := Continuum.Iteration.ListName.prod inf two level_card.le
  have m : #Mark ≤ ℵ₁ := Continuum.Iteration.ListName.prod inf (f h)
    (Continuum.Iteration.ListName.prod inf
      (f (Continuum.Iteration.ListName.prod inf h (mk_nat.le.trans inf)))
      (Continuum.Iteration.ListName.option inf two))
  let _ := fin.fintype
  rw [mk_arrow,mk_fintype t,lift_id,lift_id]
  exact (power_le_power_right m).trans (power_nat_le inf)

theorem thin (reg : κ.IsRegular) (high : ℵ₁ < κ) (big : κ ≤ #I) (f : I → Raw Idx V) :
    ∃ t : Set I, κ ≤ #t ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (f i).Agree (f j) := by
  have inf := aleph0_lt_aleph_one.trans high
  obtain ⟨r,t,sys,ht⟩ := ChainCondition.regular_system reg isRegular_aleph0 inf
    (finite_roots_lt inf) (fun i => (f i).support) big
    (fun i => lt_aleph0_iff_set_finite.mpr (f i).fin)
  obtain ⟨k⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le (inf.le.trans ht)).ne'
  have fin := (f k).fin.subset (sys.1 k k.property)
  obtain ⟨a,ha,e⟩ := Iteration.thin reg ht ((mark_size r fin).trans_lt high)
    (fun i : t => fun x : r => (f i).mark x)
  refine ⟨Subtype.val '' a,?_,?_⟩
  · exact ha.trans_eq (mk_image_eq Subtype.val_injective).symm
  · rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ ne x mx
    exact congrFun (e i mi j mj) ⟨x,sys.2 _ i.property _ j.property ne mx⟩

end Raw

namespace Table
variable (C : Table T Idx S)
  (H : Iteration.Skeleton A (Alphabet J Idx V) (C.OrderSpace V))
  (D : O → Iteration.Signals A (Alphabet J Idx V))
  [Preorder Q] {toPlan : Q → Iteration.Plan A (Alphabet J Idx V)}
  {b : Iteration.Books Q Idx} {i : O}

theorem blockCC (aligned : C.Aligned H)
    (eq : (D (Order.succ i)).accepts = C.accepts H (Order.succ i) toPlan b)
    (reg : κ.IsRegular) (high : ℵ₁ < κ) (le : ρ ≤ κ)
    (cc : Iteration.CC (H.language D) i ρ) :
    Iteration.BlockCC (H.language D) i κ := by
  intro I big p hp f hf
  let k := Order.succ i
  have acc (a : I) : C.accepts H k toPlan b (f a) (p a) := by
    rcases hf a _ (H.sat_self k (p a)) with (e|e)|⟨z,⟨x,m,h⟩,hz⟩
    · rw [e]
      exact C.nil H k toPlan b _
    · exact ((singleton_nonempty _).ne_empty e).elim
    · rw [eq] at hz
      obtain rfl := mem_singleton_iff.mp m
      exact C.accepts_down H k toPlan b h hz
  let g := fun a => unpack (f a)
  obtain ⟨t,ht,thin⟩ := Raw.thin reg high big g
  obtain ⟨a,c,ne,r,hr,ra,rc⟩ := cc t (le.trans ht) (fun a => p a) (fun a => hp a)
  have diff : a.val ≠ c.val := fun e => ne (Subtype.ext e)
  have aa := thin a a.property c c.property diff
  obtain ⟨u,ua,uc⟩ := aa.bits
  let y := (g a).join (g c) u
  have ya : value (C.paths (C.stage k)) y ≤ value (C.paths (C.stage k)) (g a) :=
    Raw.extends_value _ Finset.subset_union_left Finset.subset_union_left ua
  have yc : value (C.paths (C.stage k)) y ≤ value (C.paths (C.stage k)) (g c) :=
    Raw.extends_value _ Finset.subset_union_right Finset.subset_union_right uc
  have good : C.accepts H k toPlan b (pack y) r := by
    have l := C.accepts_down H k toPlan b ((H.through D i _ _).mp ra) (acc a)
    have m := C.accepts_down H k toPlan b ((H.through D i _ _).mp rc) (acc c)
    unfold accepts
    rw [unpack_pack]
    exact ⟨rfl,aa.check l.2 m.2 u⟩
  refine ⟨a,c,diff,r,hr,ra,rc,pack y,?_⟩
  intro w hw
  refine ⟨Or.inr ⟨r,hw,by rw [eq]; exact good⟩,?_⟩
  change H.value k (pack y) ≤ H.value k (f a) ∧ H.value k (pack y) ≤ H.value k (f c)
  rw [aligned,aligned,aligned,unpack_pack]
  exact ⟨ya,yc⟩

end Table
end
end Moore.Mixed.Block
