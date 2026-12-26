import PaperII.PositionInterval

/-! # The full adjustment at an arbitrary admissible position -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

open Preparation
open Neutral.Target (Admissible OmegaList)
open scoped Flypitch bSet

theorem protects (h : θ.IsInaccessible) (cl : ShortClosed (Order.succ θ) P) :
    Protect P θ := by
  have r : Neutral.Long.Weak.Room θ :=
    ⟨(Moore.Iteration.Ground.Prepared.of_inaccessible h).large,h.isStrongPrelimit⟩
  have z := Neutral.Adjust.old (height h.aleph0_lt.le) cl
  have d := decides (height h.aleph0_lt.le) cl
  have l : θ < Order.succ θ := Order.lt_succ _
  refine ⟨z,fun _ k => kept z (k.trans l.le),d _ ((mk_ord_toType _).trans_lt l),?_,?_⟩
  · exact fun _ v => d _ ((r.sets ((mk_ord_toType _).trans_lt v)).trans l)
  intro κ v
  have b := (mk_ord_toType κ).trans_lt v
  exact d _ ((r.prod b (r.sets b)).trans l)

theorem regular (h : θ.IsInaccessible) (s : Protect P θ) :
    StationaryName.RegularIn θ P := by
  intro α l p f t u v
  have a : #α.ToType < θ := (mk_toType _).trans_lt (lt_ord.mp l)
  obtain ⟨q,d,g,b⟩ := s.short _ (a.trans (Order.lt_succ _)) _ f p t
  have r : RegularHeight θ := ⟨h.isRegular,h.aleph0_lt⟩
  obtain ⟨j,e⟩ := r.strict_bound a g
  obtain ⟨w,k,i,m⟩ := (some_at ..).mp (v j) q d
  obtain ⟨z,a',x,n⟩ := (some_at ..).mp m w le_rfl
  have eq := u z (a'.trans (k.trans d)) i (g i) x.val (Value.down _ (a'.trans k) (b i)) n
  exact x.property.not_gt (eq.symm.trans_lt (e i))

/-- The optional preparation produces one actual order with a
selected surviving ground ordinal. All positions in the adjusted
interval are calculated by the same order, including at limits. -/
structure Prepared (P : Type) [Preorder P] [Nonempty P] (θ κ : K) (β : O) : Prop where
  high : θ < κ
  greatest : ∃ u : P, ∀ y, y ≤ u
  closed : ShortClosed (Order.succ θ) P
  protects : Protect P θ
  regular : StationaryName.RegularIn θ P
  initial : ∀ ξ ≤ θ.ord, (ℵ₀ : K).ord ≤ ξ →
      (Neutral.Target.Initial P ξ ↔ ∃ i ≤ θ.ord, (ℵ_ i : K).ord = ξ)
  preserved : Preserved P κ
  list : OmegaList P κ
  power : Moore.Common.sameSize (bSet.functions (ground P (ℵ₀ : K).ord) (ground P κ.ord))
      (ground P κ.ord) = ⊤
  scale : ∃ F, Scale P θ κ β F

theorem prepare (h : θ.IsInaccessible) {β : O} (pos : 0 < β) (good : Good β) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (κ : K), Prepared P θ κ β := by
  obtain ⟨L⟩ := plan θ β.ToType
  obtain ⟨nonempty,cof⟩ := bounds pos good
  let _ := nonempty
  obtain ⟨u⟩ := (inferInstance : Nonempty L.Whole)
  obtain ⟨p,_,κ,l,min,eq⟩ := chooseInitial u L.finish
  have hi := h.aleph0_lt.le
  have cl := below_closed (L.closed hi) p
  have room := protects h cl
  have lists := omegaList hi cl (below_counts eq l (L.countable hi cof p))
  have pw := Neutral.Target.power_value lists
  have high : θ < κ := by
    by_contra! sm
    apply L.strict_level pos le_rfl hi p
    rw [L.start_level pos,L.end_level]
    exact (old sm).trans eq.1
  have prot := same room.short θ.ord (h.aleph_ord.le.trans (Order.lt_succ θ).le)
  rw [h.aleph_ord] at prot
  exact ⟨Iic p,inferInstance,inferInstance,κ,high,⟨⟨p,mem_Iic.mpr le_rfl⟩,fun x => mem_Iic.mp x.property⟩,
    cl,room,regular h room,prot,
    keep_below min,lists,pw,L.level,L.scale hi pos l eq⟩

theorem adjustment (h : θ.IsInaccessible) {η : O} (d : Admissible η) :
    η = 1 ∨ η = 2 ∨ ∃ β : O, 0 < β ∧ 2 + β = η ∧
      ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (κ : K), Prepared P θ κ β := by
  rcases d.1.eq_or_lt with eq|lt
  · exact .inl eq.symm
  have a : 2 ≤ η := by
    simpa only [Order.succ_eq_add_one,one_add_one_eq_two] using Order.succ_le_of_lt lt
  obtain ⟨β,rfl,g⟩ := Neutral.Target.eta_cases a d.2
  rcases eq_or_ne β 0 with rfl|nz
  · exact .inr (.inl (add_zero _))
  have pos := pos_iff_ne_zero.mpr nz
  exact .inr (.inr ⟨β,pos,rfl,prepare h pos g⟩)

end PaperII.Position
end
