import PaperII.ProductNames

/-! # Deciding a family of Boolean values on the closed coordinate

The factor Y adds no new sequences of length at most θ to the R-extension.
We prove a local statement for actual Boolean values and apply it to
regularity and to the enumeration of the reals. -/
namespace PaperII.Product
open Cardinal Continuum Preparation Set Value StationaryName
noncomputable section
variable {θ : Cardinal.{0}} {Y R : Type} [Preorder Y] [Preorder R]

def right (Y R : Type) [Preorder Y] [Preorder R] : Projection (Y × R) R where
  proj := Prod.snd
  mono _ _ h := h.2
  lift p r h := ⟨(p.1,r),⟨le_rfl,h⟩,le_rfl⟩

theorem one_bit (reg : RegularHeight θ) (cl : ShortClosed (Order.succ θ) Y)
    (cc : ChainCondition θ R) (b : Value (Y × R)) (y : Y) :
    ∃ z ≤ y, ∃ v : Value R, ∀ p : Y × R, p.1 ≤ z → (b.atCond p ↔ v.atCond p.2) := by
  obtain ⟨T,sub,anti,pred⟩ := antichain {p | b.atCond p}
  have c : ShortClosed θ Y := Batch.shorter (Order.lt_succ _).le cl
  obtain ⟨q,l,A,sm,g⟩ := restrict_anti reg c (quotient reg cl cc) anti y
  let a (i : A) := i.val.val
  let D (i : A) (r : Y) := r ≤ (a i).1 ∨ ¬ Compatible r (a i).1
  obtain ⟨z,k,h⟩ := Batch.together reg c sm q D (by
    intro i r _
    by_cases t : Compatible r (a i).1
    · obtain ⟨s,d,u⟩ := t
      exact ⟨s,d,.inl u⟩
    exact ⟨r,le_rfl,.inr t⟩) (by
    intro i r s d t
    exact t.imp d.trans (fun m ⟨w,j,u⟩ => m ⟨w,j.trans d,u⟩))
  refine ⟨z,k.trans l,close (fun r => b.atCond (z,r)),?_⟩
  intro p u
  constructor
  · intro on r rp
    obtain ⟨w,t,d,m,n⟩ := pred (p.1,r) (b.down (p := p) ⟨le_rfl,rp⟩ on)
    let i : A := ⟨⟨w,t⟩,g _ ⟨d.1,m.1.trans (u.trans k),n.1⟩⟩
    have f := (h i).resolve_right fun no => no ⟨d.1,m.1.trans u,n.1⟩
    exact ⟨d.2,m.2,b.down (p := w) ⟨f,n.2⟩ (sub t)⟩
  intro t
  apply b.regular
  intro r rp
  obtain ⟨s,j,w⟩ := t r.2 rp.2
  exact ⟨(r.1,s),⟨le_rfl,j⟩,b.down (p := (z,s)) ⟨rp.1.trans u,le_rfl⟩ w⟩

theorem many_bits {I : Type} (reg : RegularHeight θ) (cl : ShortClosed (Order.succ θ) Y)
    (cc : ChainCondition θ R) (small : #I ≤ θ) (b : I → Value (Y × R)) (y : Y) :
    ∃ z ≤ y, ∃ v : I → Value R, ∀ i, ∀ p : Y × R, p.1 ≤ z →
      ((b i).atCond p ↔ (v i).atCond p.2) := by
  let D (i : I) (z : Y) := ∃ v : Value R, ∀ p : Y × R, p.1 ≤ z →
    ((b i).atCond p ↔ v.atCond p.2)
  obtain ⟨z,l,h⟩ := Batch.together (Neutral.Adjust.height reg.unct.le) cl
    (small.trans_lt (Order.lt_succ _)) y D (fun i t _ => one_bit reg cl cc (b i) t)
    (by
      rintro i r s d ⟨v,t⟩
      exact ⟨v,fun p k => t p (k.trans d)⟩)
  choose v m using h
  exact ⟨z,l,v,m⟩

theorem reg_transfer {μ : Cardinal.{0}} (reg : RegularHeight θ)
    (cl : ShortClosed (Order.succ θ) Y) (cc : ChainCondition θ R) (le : μ ≤ θ)
    (a : RegularIn μ R) : RegularIn μ (Y × R) := by
  intro α lt p f total single cofinal
  have sm : #(α.ToType × Index μ) ≤ θ :=
    Continuum.Iteration.ListName.prod reg.unct.le
      (((mk_toType α).trans_lt (lt_ord.mp lt)).le.trans le) ((mk_ord_toType _).le.trans le)
  obtain ⟨z,l,v,g⟩ := many_bits reg cl cc sm (Function.uncurry f) p.1
  apply a α lt p.2 (Function.curry v)
  · intro i
    apply (some_at ..).mpr
    intro r h
    obtain ⟨t,k,j,x⟩ := (some_at ..).mp (total i) (z,r) ⟨l,h⟩
    exact ⟨t.2,k.2,j,(g (i,j) t k.1).mp x⟩
  · intro r h i j k d e
    exact single (z,r) ⟨l,h⟩ i j k ((g (i,j) _ le_rfl).mpr d) ((g (i,k) _ le_rfl).mpr e)
  intro j
  apply (some_at ..).mpr
  intro r h
  obtain ⟨t,k,i,x⟩ := (some_at ..).mp (cofinal j) (z,r) ⟨l,h⟩
  obtain ⟨w,m,d,u⟩ := (some_at ..).mp x t le_rfl
  refine ⟨w.2,m.2.trans k.2,i,(some_at ..).mpr ?_⟩
  intro s b
  exact ⟨s,le_rfl,d,Value.down _ b ((g (i,d.val) w (m.1.trans k.1)).mp u)⟩

open Moore.Iteration

theorem identify (reg : RegularHeight θ)
    (cl : ShortClosed (Order.succ θ) Y) (o : Neutral.CHDom.Frame R θ) :
    SecondUncountable (Y × R) θ := by
  have mu := reg_transfer reg cl o.chain o.second.larger.le o.second.firstRegular
  have hi := reg_transfer reg cl o.chain le_rfl o.second.secondRegular
  exact ⟨o.second.larger,preserved_of_regular mu,mu,preserved_of_regular hi,hi,
    fun β pos lt => Neutral.Long.carry_surj (right Y R) (o.second.collapse β pos lt)⟩

theorem list_transfer {μ : Cardinal.{0}} (reg : RegularHeight θ)
    (cl : ShortClosed (Order.succ θ) Y) (cc : ChainCondition θ R)
    (a : Enumerates R ℵ₀ μ) : Enumerates (Y × R) ℵ₀ μ := by
  obtain ⟨F,g⟩ := a
  refine ⟨fun j i => BooleanTest.pull (right Y R) (F j i),?_⟩
  intro X p
  obtain ⟨z,l,v,h⟩ := many_bits reg cl cc ((mk_ord_toType _).le.trans reg.unct.le) X p.1
  obtain ⟨r,k,j,d⟩ := g v p.2
  exact ⟨(z,r),⟨l,k⟩,j,fun i t b => (d i t.2 b.2).trans (h i t b.1).symm⟩

end
end PaperII.Product
