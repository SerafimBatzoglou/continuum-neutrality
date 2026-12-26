import PaperII.PositionCover

/-! # Countable powers at arbitrary final positions -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

/-- The condition needed at the right endpoint of the segment of
positions. It covers successors and limits of uncountable cofinality. -/
def BoundedCounts (J : Type) [LinearOrder J] :=
  ∀ f : Index ℵ₀ → J, ∃ j, ∀ k, f k ≤ j

theorem bounds {β : O} (pos : 0 < β) (good : Good β) :
    Nonempty β.ToType ∧ BoundedCounts β.ToType := by
  refine ⟨⟨Ordinal.ToType.mk ⟨0,pos⟩⟩,?_⟩
  intro f
  rcases good with z|⟨γ,rfl⟩|⟨_,cf⟩
  · exact (pos.ne' z).elim
  · refine ⟨Ordinal.ToType.mk ⟨γ,by change γ < γ+1; exact Order.lt_succ γ⟩,?_⟩
    intro k
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    rw [OrderIso.symm_apply_apply]
    change (f k).toOrd.val ≤ γ
    exact Order.lt_succ_iff.mp (show (f k).toOrd.val < Order.succ γ from (f k).toOrd.property)
  · have nc : ¬ IsCofinal (range f) := by
      intro co
      have e := Order.cof_le co
      rw [Ordinal.cof_toType] at e
      exact cf.not_ge (e.trans (mk_range_le.trans_eq (mk_ord_toType _)))
    unfold IsCofinal at nc
    push Not at nc
    obtain ⟨j,e⟩ := nc
    exact ⟨j,fun k => (e _ (mem_range_self k)).le⟩

omit [Preorder P] in
theorem sizeLabel [Nonempty P] (hi : ℵ₀ ≤ κ) :
    #(Index ℵ₀ → Index (jump P κ)) ≤ #(Label P κ) := by
  have s : max κ #P ≤ #(Index κ × P) := by
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨j⟩ := Index.nonempty hi
    exact max_le ((mk_ord_toType _).ge.trans
      (mk_le_of_injective (f := fun i : Index κ => (i,p)) (fun _ _ h => congrArg Prod.fst h)))
      (mk_le_of_injective (f := fun a : P => (j,a)) (fun _ _ h => congrArg Prod.snd h))
  have inf := hi.trans ((le_max_left ..).trans s)
  unfold Label
  rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
  apply le_trans _ (mk_le_of_injective (f := @Sum.inr (Index (jump P κ)) (Set (Index κ × P)))
    Sum.inr_injective)
  rw [mk_set]
  apply (power_le_power_right (show jump P κ ≤ 2 ^ #(Index κ × P) from
    Order.succ_le_of_lt (s.trans_lt (cantor _)))).trans
  rw [← power_mul,mul_eq_left inf inf aleph0_ne_zero]

namespace Plan
variable [LinearOrder J] (L : Plan θ J)

def finish := max θ (⨆ i, L.goal i)

theorem goal_le (i : J) : L.goal i ≤ L.finish :=
  (le_ciSup Cardinal.bddAbove_of_small i).trans (le_max_right ..)

theorem base_lt (i : J) : L.base i < L.finish := (L.step i).trans_le (L.goal_le i)

theorem goal_strict : StrictMono L.goal := fun _ j h => (L.earlier h).trans_lt (L.step j)

theorem stages : #J ≤ L.finish := by
  let f (i : J) : Index L.finish := Ordinal.ToType.mk ⟨(L.base i).ord,ord_lt_ord.mpr (L.base_lt i)⟩
  have inj : Function.Injective f := by
    intro i j h
    exact L.increasing.injective (ord_injective
      (congrArg Subtype.val (Ordinal.ToType.mk.injective h)))
  exact (mk_le_of_injective inj).trans_eq (mk_ord_toType _)

theorem past [Nonempty J] {a : K} (l : a < L.finish) : ∃ i, a < L.goal i := by
  rcases lt_max_iff.mp l with t|t
  · obtain ⟨i⟩ := ‹Nonempty J›
    exact ⟨i,t.trans ((L.start i).trans_lt (L.step i))⟩
  exact (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp t

abbrev Blocks := Σ j, Index (L.goal j)

theorem small (hi : ℵ₀ ≤ θ) : #L.Blocks ≤ L.finish := by
  unfold Blocks
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => L.finish) (fun i => (mk_ord_toType _).le.trans (L.goal_le i))).trans
  rw [sum_const,lift_id,lift_id]
  exact (mul_le_mul' L.stages le_rfl).trans_eq (mul_eq_self (hi.trans (le_max_left ..)))

def includeAt (i : J) : Index (L.goal i) ↪ Index L.finish where
  toFun x := Ordinal.ToType.mk ⟨x.toOrd.val,x.toOrd.property.trans_le (ord_le_ord.mpr (L.goal_le i))⟩
  inj' := by
    intro a b h
    have eq := (@Ordinal.ToType.mk L.finish.ord).injective h
    have e := congrArg Subtype.val eq
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext e)

theorem range_below [Nonempty J] (b : BoundedCounts J) (f : Index ℵ₀ → Index L.finish) :
    ∃ j, ∃ g : Index ℵ₀ → Index (L.goal j), L.includeAt j ∘ g = f := by
  choose i k using fun n => L.past (lt_ord.mp (f n).toOrd.property)
  obtain ⟨j,h⟩ := b i
  refine ⟨j,fun n => Ordinal.ToType.mk ⟨(f n).toOrd.val,lt_ord.mpr
    ((k n).trans_le (L.goal_strict.monotone (h n)))⟩,?_⟩
  funext n
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  change ((@Ordinal.ToType.mk L.finish.ord).symm (Ordinal.ToType.mk _)).val = (f n).toOrd.val
  rw [OrderIso.symm_apply_apply]
  change ((@Ordinal.ToType.mk (L.goal j).ord).symm (Ordinal.ToType.mk _)).val = _
  rw [OrderIso.symm_apply_apply]

variable [WellFoundedLT J]

theorem countStage (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) :
    Covers p (Index (L.goal i)) (Index ℵ₀ → Index (L.goal i)) := by
  let _ := L.occupied
  exact (L.coversLabels hi i p).trans (cover (sizeLabel (hi.trans (L.start i))))

theorem countable [Nonempty J] (hi : ℵ₀ ≤ θ) (b : BoundedCounts J) (p : L.Whole) :
    Covers p (Index L.finish) (Index ℵ₀ → Index L.finish) := by
  let D := fun j => Classical.choice (L.countStage hi j p)
  have size : #L.Blocks ≤ #(Index L.finish) := (L.small hi).trans_eq (mk_ord_toType _).symm
  apply (cover size).trans
  let B (a : L.Blocks) (f : Index ℵ₀ → Index L.finish) := ⨆ g :
      {g : Index ℵ₀ → Index (L.goal a.1) // L.includeAt a.1 ∘ g = f},
      (D a.1).bit a.2 g.val
  refine ⟨⟨B,?_,?_⟩⟩
  · intro q l a f g u v
    obtain ⟨r,d,x,w⟩ := (some_at ..).mp u q le_rfl
    obtain ⟨s,k,y,m⟩ := (some_at ..).mp v r d
    have eq := (D a.1).single s (k.trans (d.trans l)) a.2 x.val y.val (Value.down _ k w) m
    exact x.property.symm.trans ((congrArg (fun u => L.includeAt a.1 ∘ u) eq).trans y.property)
  intro f
  obtain ⟨j,g,e⟩ := L.range_below b f
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,i,w⟩ := (some_at ..).mp ((D j).hits g) q l
  exact ⟨r,d,⟨j,i⟩,BooleanTest.Game.pick_at
    (⟨g,e⟩ : {g : Index ℵ₀ → Index (L.goal j) // L.includeAt j ∘ g = f}) w⟩

end Plan

end PaperII.Position
end
