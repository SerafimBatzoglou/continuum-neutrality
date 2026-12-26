import PaperII.Fixed
import PaperII.MeasureLift

/-! # The CH calculation directly from a collapsing stage

The long iteration may start in an arbitrary ground. Below the first
large collapse, totality suffices to force CH, even when ground CH fails.
The projection lemma needs the laws only on the already built segment.
-/
namespace PaperII.FirstCollapse
open Moore Moore.Iteration Neutral Neutral.Long Neutral.ListStep.Prefix
open Cardinal Continuum Preparation Set Ordinal
noncomputable section
variable {P : Type} [Preorder P] {θ κ : Long.K} {L : Book θ}

theorem decided (t : Total P) : Adjust.Decides P ℵ₁ := by
  intro J size X p
  have : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp size)
  let D := fun i => {q | (X i).atCond q ∨ (X i)ᶜ.atCond q}
  have d (i) : Dense (D i) := (X i).casesAt
  obtain ⟨q,k,g⟩ := together t D d p
  refine ⟨q,k,{i | (X i).atCond q},fun i r l => ⟨fun m => ?_,Value.down _ l⟩⟩
  obtain ⟨z,h|h,y⟩ := g i
  · exact Value.down _ y h
  exact (h r (l.trans y) m).elim

theorem enumerated (t : Total P) (sz : 𝔠 ≤ κ)
    (u : Surjects P (Index ℵ₁) (Index κ)) : Enumerates P ℵ₀ ℵ₁ := by
  apply Adjust.enumerates aleph0_lt_aleph_one (decided t)
  apply Long.shrink u
  rw [mk_set,mk_ord_toType,mk_ord_toType]
  exact sz

theorem endpoint [Nonempty P] (h : θ.IsInaccessible) (t : Total P)
    (s : SecondUncountable P θ) : PhiTree.Boolean.continuumEq P ℵ₁ = ⊤ := by
  have l : (𝔠 : Long.K) < θ := h.isStrongPrelimit h.aleph0_lt
  have p : (0 : Ordinal.{0}) < (𝔠 : Long.K).ord :=
    isRegular_aleph_one.ord_pos.trans_le (ord_le_ord.mpr aleph_one_le_continuum)
  exact Common.ch_value (enumerated t le_rfl (s.collapse _ p (ord_lt_ord.mpr l)))

variable {W : Run L} {i j : Stage θ}

def project (v : ∀ k < i, Law (W.before k) (W k)) (h : j < i) :
    @Projection (Past L i) (Next L j) (W.before i) (W j) := by
  let _ := W.before i
  let _ := W j
  refine { proj := fun p => p.view j, mono := fun _ _ l => l _ h, lift := ?_ }
  intro p q l
  let r := Plan.splice p.send q
  have e : (r.cut i).view j = q := (Plan.earlier _ h).trans (Plan.at_splice _ q)
  refine ⟨r.cut i,?_,e.le⟩
  intro k hk
  change k < i at hk
  rw [Plan.earlier _ hk]
  change (W k).le (r.view k) (p.send.view k)
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rcases lt_trichotomy k j with a|rfl|a
    · rw [Plan.before_splice _ _ a,← p.send.earlier a]
      exact (v j h).base l k a
    · rw [Plan.at_splice]
      exact l
    change (W k).le (r.cut k,r.val k) (p.send.cut k,p.send.val k)
    rw [show r.val k = p.send.val k from Plan.after_splice _ q a]
    apply (v k hk).same
    intro m g
    rw [Plan.earlier _ g,Plan.earlier _ g]
    exact ih _ g (lt_trans (show m < k from g) hk)

theorem prior (v : ∀ k < i, Law (W.before k) (W k)) (h : j < i)
    (t : @Total (Past L i) (W.before i)) (sz : 𝔠 ≤ κ)
    (u : @Surjects (Next L j) (W j) (Index ℵ₁) (Index κ)) :
    @Enumerates (Past L i) (W.before i) ℵ₀ ℵ₁ := by
  let _ := W.before i
  let _ := W j
  exact enumerated t sz (Long.carry_surj (project v h) u)

theorem first_of_rules {M : Long.K → Prop} {s : Source θ M}
    {t : Aside.Tests (Aside.Labels s)} (pr : Aside.Preservation t)
    (r : Aside.Single s ACode.a t) :
    let _ := (Aside.order s ACode.a t).last
    let R := Whole (Aside.Labels s)
    SecondUncountable R θ ∧ Target.Effects R θ ∧ Realizes R PaperII.P ℵ₁ := by
  let _ := (Aside.order s ACode.a t).last
  have fr := Aside.endpoint pr r
  have tot := (Aside.total pr r).total
  have forced := Aside.literal pr r
  exact ⟨fr.second,Target.effects (Iteration.Ground.Prepared.of_inaccessible s.inaccessible)
    (CH.traces tot) fr.chain fr.second,
    (CHDom.force_iff fr).mpr (((CHDom.force_iff fr).mp forced).left _),
    endpoint s.inaccessible tot fr.second⟩

end
end PaperII.FirstCollapse
