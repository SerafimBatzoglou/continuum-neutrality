import PaperII.ProductIndex
import PaperII.FirstCollapse

/-! # Cardinal and ordinal cofinality preservation in the ground-target theorem -/
namespace PaperII
open Cardinal Continuum Preparation Batch Value Set Moore Moore.Iteration Neutral
noncomputable section
variable {θ κ : Cardinal.{0}} {R : Type} [Preorder R] {α : Ordinal.{0}}

def Unbounded {I : Type} (f : I → α.ToType → Value R) (p : R) : Prop :=
  ∀ x : α.ToType, ∀ q ≤ p, ∃ r ≤ q, ∃ i y, x ≤ y ∧ (f i y).atCond r

/-- The original cofinality, as an initial ordinal, is still the least
length of a cofinal map. The lower bound is local below every condition. -/
def KeepsCof (R : Type) [Preorder R] (α : Ordinal.{0}) : Prop :=
  Preserved R α.cof ∧
  (∃ f : Index α.cof → α.ToType → Value R, ∀ p, FunctionAt f p ∧ Unbounded f p) ∧
  ∀ β < α.cof.ord, ∀ (f : Ordinal.ToType β → α.ToType → Value R) p,
    FunctionAt f p → ¬ Unbounded f p

theorem keepsCof (h : θ.IsInaccessible) (cc : ChainCondition θ R)
    (le : θ ≤ α.cof) : KeepsCof R α := by
  refine ⟨preserved_above h.isRegular h.aleph0_lt cc le,?_,?_⟩
  · obtain ⟨s,a,b⟩ := Order.exists_cof_eq α.ToType
    have eq : #(Index α.cof) = #s := (mk_ord_toType _).trans
      ((Ordinal.cof_toType _).symm.trans b.symm)
    obtain ⟨e⟩ := Cardinal.eq.mp eq
    refine ⟨fun i x => Value.const R (x = (e i).val),fun p =>
      ⟨⟨fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,_,rfl⟩,
      fun _ _ _ _ _ hx hy => Eq.trans hx (Eq.symm hy)⟩,?_⟩⟩
    intro x q _
    obtain ⟨y,m,k⟩ := a x
    exact ⟨q,le_rfl,e.symm ⟨y,m⟩,y,k,by change y = _; simp⟩
  intro β lt f p fn co
  let s (i) := {y | ∃ q ≤ p, (f i y).atCond q}
  have sm (i) : #(s i) < α.cof := by
    choose q hq a using fun j : s i => j.property
    by_contra! l
    obtain ⟨x,y,ne,r,rx,ry⟩ := cc.many q (le.trans l)
    exact ne (Subtype.ext (fn.single r (rx.trans (hq x)) i _ _
      (Value.down _ rx (a x)) (Value.down _ ry (a y))))
  have large : IsCofinal (⋃ i, s i) := by
    intro x
    obtain ⟨q,k,i,y,l,a⟩ := co x p le_rfl
    exact ⟨y,mem_iUnion.mpr ⟨i,q,k,a⟩,l⟩
  have rg : α.cof.IsRegular := ⟨h.aleph0_lt.le.trans le,(Ordinal.cof_ord_cof _).ge⟩
  have al := (mk_toType β).trans_lt (lt_ord.mp lt)
  have bound : #(⋃ i, s i) < α.cof :=
    mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
      (mul_lt_of_lt rg.aleph0_le al (iSup_lt_of_lt_cof_ord (al.trans_le rg.le_cof_ord) sm)))
  exact bound.not_ge ((Ordinal.cof_toType _).symm.le.trans (Order.cof_le large))

structure Retains (R : Type) [Preorder R] (θ : Cardinal.{0}) : Prop where
  low : SecondUncountable R θ
  cardinals : ∀ κ ≥ θ, Preserved R κ
  cofinalities : ∀ α : Ordinal.{0}, θ ≤ α.cof → KeepsCof R α

theorem retains (h : θ.IsInaccessible) (fr : CHDom.Frame R θ) : Retains R θ :=
  ⟨fr.second,fun _ k => preserved_above h.isRegular h.aleph0_lt fr.chain k,
    fun _ k => keepsCof h fr.chain k⟩

namespace Position
theorem one (s : SecondUncountable R θ) : Indexed R ℵ₀ ℵ₁ 1 := by
  suffices Interval R ℵ₀ ℵ₁ 1 (fun i => if i = 0 then ℵ₀ else ℵ₁) from
    (this.enumerate countable_preserved s.first).indexed
  refine ⟨by simp,fun _ => by simp only [one_ne_zero,↓reduceIte]; exact ⟨old le_rfl,old le_rfl⟩,?_,?_⟩
  · intro i j l g p
    rcases Target.two (g.trans_lt one_lt_two) with rfl|rfl
    · exact (not_lt_of_ge bot_le l).elim
    rcases Target.two (l.trans one_lt_two) with rfl|rfl
    · simp only [one_ne_zero,↓reduceIte]
      exact preserved s.first p _ aleph0_lt_aleph_one p le_rfl
    exact (lt_irrefl _ l).elim
  intro μ k l p
  rcases k.eq_or_lt with e|d
  · refine ⟨p,le_rfl,0,bot_le,?_⟩
    simp only [↓reduceIte]
    exact ⟨old e.le,old e.ge⟩
  refine ⟨p,le_rfl,1,le_rfl,?_⟩
  simp only [one_ne_zero,↓reduceIte]
  exact ⟨old (aleph_one_le_iff.mpr d),old l⟩

theorem two (s : SecondUncountable R θ) : Indexed R ℵ₀ θ 2 := by
  have a : Interval R θ θ 0 (fun _ => θ) := by
    refine ⟨rfl,fun _ => ⟨old le_rfl,old le_rfl⟩,?_,?_⟩
    · exact fun _ _ l d => (not_lt_of_ge (d.trans bot_le) l).elim
    exact fun _ h k p => ⟨p,le_rfl,0,le_rfl,old h,old k⟩
  simpa only [add_zero] using ((a.shift s).enumerate countable_preserved s.second).indexed

end Position
end
end PaperII
