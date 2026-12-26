import PaperII.Theorems
import PaperII.CHSecondComplete
/-! # Scheduling both types of request, with cofinal collapse stages -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {θ : Long.K} {L : Book θ} {W : Run L}

abbrev Bits (L : Book θ) := CH.Cell → {s : Set (Whole L) // #s < θ}
abbrev Page (L : Book θ) := Unit ⊕ Question θ BCode.b (Whole L) ⊕ Bits L

theorem page_size (h : θ.IsInaccessible) (b : Long.Bounded L) : #(Page L) ≤ θ := by
  have low := CH.cell_size.trans_lt (Iteration.Ground.Prepared.of_inaccessible h).large
  have m : #(Bits L) ≤ θ := by
    rw [Bits,mk_arrow,lift_id,lift_id]
    exact (power_le_power_right (Long.sets h (b.whole h))).trans (powers h _ low)
  rw [Page,mk_sum,mk_sum,lift_id,lift_id,lift_id,lift_id,mk_unit]
  exact add_le_of_le h.aleph0_lt.le (one_lt_aleph0.trans h.aleph0_lt).le
    (add_le_of_le h.aleph0_lt.le (qsize h (b.whole h) _) m)

def Reads {i : Stage θ} [Preorder (Past L i)] (a : Bits L) (N : Input (Past L i)) :=
  ∀ t, CH.atCell N t = Iteration.readSet ((fun p : Whole L => p.cut i) '' (a t).val)

theorem find_page (h : θ.IsInaccessible) (b : Long.Bounded L) (v : W.Valid)
    (M : @Input (Whole L) W.last) :
    ∃ i a, agenda θ (Page L) i = some (.inr (.inr a)) ∧
      ∃ N : @Input (Past L i) (W.before i), @Reads θ L i (W.before i) a N ∧
        @UBool.ExtendsInput _ _ (W.before i) W.last
          (@CH.Cut.map _ _ (W.before i) W.last (Run.initCut v i)) M N := by
  let _ := W.last
  choose s d e using fun t => Iteration.positive (CH.atCell M t)
  have cc := Run.chain v h b
  have sm (t) : #(s t) < θ := by
    by_contra! l
    obtain ⟨x,y,k,u⟩ := cc.many (fun j : s t => j.val) l
    exact d t x.property y.property (fun g => k (Subtype.ext g)) u
  let a : Bits L := fun t => ⟨s t,sm t⟩
  have low := CH.cell_size.trans_lt (Iteration.Ground.Prepared.of_inaccessible h).large
  have sz : #(⋃ t, s t) < θ :=
    mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular h.isRegular low sm)
  obtain ⟨j,k⟩ := Long.bounded h sz
  obtain ⟨i,l,p⟩ := later h (page_size h b) (.inr (.inr a)) j
  let _ := W.before i
  let π := Run.initCut v i
  let D (t) := Iteration.readSet (π.proj '' (s t))
  have z (t) : CH.atCell M t = BooleanTest.pull π.map (D t) := by
    apply (e t).symm.trans
    apply π.bits
    intro q m
    exact ⟨_,q.sameCut (fun _ r => (k q (mem_iUnion.mpr ⟨t,m⟩) r).trans_le l)⟩
  obtain ⟨N,u⟩ := π.descend M D z
  have same (t) : CH.atCell M t = BooleanTest.pull π.map (CH.atCell N t) := by
    rcases t with t|⟨j,k⟩
    · exact u.1 t
    exact u.2 j k
  refine ⟨i,a,p,N,?_,u⟩
  intro t
  change CH.atCell N t = D t
  have eq := (same t).symm.trans (z t)
  apply Value.ext
  intro q
  have g : (CH.atCell N t).atCond (π.proj (π.send q)) ↔ (D t).atCond (π.proj (π.send q)) :=
    iff_of_eq (congrArg (fun y : Value (Whole L) => y.atCond (π.send q)) eq)
  rwa [π.left] at g

open Moore.Iteration (Surjects)

def CofinalDrops (W : Run L) : Prop :=
  ∀ α : Ordinal.{0}, 0 < α → α < θ.ord →
    ∃ i, @Surjects (Long.Next L i) (W i) (Index ℵ₁) α.ToType

def Drop (i : Stage θ) (F : Preorder (Long.Next L i)) :=
  0 < i.toOrd.val → @Surjects (Long.Next L i) F (Index ℵ₁) i.toOrd.val.ToType

theorem cofinal (h : θ.IsInaccessible) (b : Long.Bounded L)
    (drop : ∀ i, agenda θ (Page L) i = some (.inl ()) → Drop i (W i)) :
    CofinalDrops W := by
  intro α p t
  let j : Stage θ := Ordinal.ToType.mk ⟨α,t⟩
  obtain ⟨i,k,g⟩ := later h (page_size h b) (.inl ()) j
  have l : α ≤ i.toOrd.val := by
    have u : j.toOrd.val ≤ i.toOrd.val := k
    simpa [j,Ordinal.ToType.toOrd] using u
  let _ := W i
  let _ : Nonempty α.ToType := ⟨Ordinal.ToType.mk ⟨0,p⟩⟩
  refine ⟨i,shrink (drop i g (p.trans_le l)) ?_⟩
  rw [mk_toType,mk_toType]
  exact Ordinal.card_le_card l

theorem frame (h : θ.IsInaccessible) (b : Long.Bounded L) (v : W.Valid)
    (d : CofinalDrops W) (t : @Total (Whole L) W.last) :
    @CHDom.Frame (Whole L) W.last θ := by
  let _ := W.last
  have cc := Run.chain v h b
  have a : StationaryName.RegularIn ℵ₁ (Whole L) := by
    intro α l p f tot one co
    have cf := aleph0_lt_aleph_one.trans_eq (isRegular_aleph_one.cof_ord.symm)
    apply Target.trace_lower (CH.traces t) cf α l f p ⟨tot,one⟩
    intro x q k
    obtain ⟨r,m,i,g⟩ := (Value.some_at ..).mp (co x) q k
    obtain ⟨s,u,y,w⟩ := (Value.some_at ..).mp g r le_rfl
    exact ⟨s,u.trans m,i,y.val,y.property,w⟩
  have z := Iteration.reg_of_cc h.isRegular h.aleph0_lt le_rfl cc
  refine ⟨cc,(Iteration.Ground.Prepared.of_inaccessible h).large,
    Iteration.preserved_of_regular a,a,Iteration.preserved_of_regular z,z,?_⟩
  intro α p k
  obtain ⟨i,g⟩ := d _ p k
  let _ := W i
  exact carry_surj (Run.stepCut v i).map g

theorem ready {a : Logic.Claim} (h : θ.IsInaccessible) (v : W.Valid) (d : CofinalDrops W) (x : Question θ a (Whole L)) :
    ∃ i : Stage θ, ∀ j ≥ i, available j (scope x) ∧
      @Ready θ a (Past L j) (W.before j) _ (front x j) := by
  obtain ⟨b,k⟩ := bounded h (scoped_size h x)
  let f := fun i => width (tuple x i)
  let ρ := max ℵ₀ (⨆ i, f i)
  have small (i) : f i < θ := width_lt h _ (x i).property
  have l : ρ < θ := max_lt h.aleph0_lt
    (iSup_lt_of_lt_cof_ord ((mk_lt_aleph0.trans h.aleph0_lt).trans_le h.le_cof_ord) small)
  have pos : 0 < ρ.ord := isRegular_aleph0.ord_pos.trans_le (ord_le_ord.mpr (le_max_left _ _))
  obtain ⟨t,u⟩ := d ρ.ord pos (ord_lt_ord.mpr l)
  let z : Stage θ := Ordinal.ToType.mk ⟨Order.succ t.toOrd.val,
    (isSuccLimit_ord h.aleph0_lt.le).succ_lt t.toOrd.property⟩
  have tz : t < z := by
    change t.toOrd.val < z.toOrd.val
    simp [z,Ordinal.ToType.toOrd]
  refine ⟨max b z,fun j g => ⟨fun p m i r => (k p m r).trans_le ((le_max_left _ _).trans g),?_⟩⟩
  let _ := W.before j
  let _ := W t
  have y := carry_surj (Run.project v (tz.trans_le (show z ≤ j from (le_max_right _ _).trans g))) u
  have bd : BddAbove (range f) := ⟨θ,by rintro _ ⟨i,rfl⟩; exact (small i).le⟩
  exact fun i => within (ρ := ρ) y (packed h _ (x i).property _
    ((le_ciSup bd i).trans (le_max_right _ _)))

end
end PaperII.Small
