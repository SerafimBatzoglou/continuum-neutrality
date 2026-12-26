import Neutral.Powers
import Neutral.LocalResult
import Neutral.Arithmetic

/-! Cofinality verified directly with graph names. Ground cofinalities
at least θ survive the θ-cc. The smaller uncountable cofinalities become
ω₁ in a proper collapse to the second uncountable cardinal. -/
namespace Neutral.Target
open Cardinal Set Continuum Value Preparation.Batch
open Moore Moore.Iteration
open scoped Classical
noncomputable section

variable {P I : Type} [Preorder P] {κ θ ρ : K}

def Reaches (f : I → Index κ → Value P) (p : P) : Prop :=
  ∀ x : Index κ, ∀ q ≤ p, ∃ r ≤ q, ∃ i y, x ≤ y ∧ (f i y).atCond r

def Lower (P : Type) [Preorder P] (κ ρ : K) : Prop :=
  ∀ α < ρ.ord, ∀ (f : Ordinal.ToType α → Index κ → Value P) p,
    FunctionAt f p → ¬ Reaches f p

def Upper (P : Type) [Preorder P] (κ ρ : K) : Prop :=
  ∃ f : Index ρ → Index κ → Value P, ∀ p, FunctionAt f p ∧ Reaches f p

def CofIn (P : Type) [Preorder P] (κ ρ : K) : Prop := Lower P κ ρ ∧ Upper P κ ρ

theorem cofinal_map (κ : K) : ∃ g : Index κ.ord.cof → Index κ, IsCofinal (range g) := by
  obtain ⟨s,h,e⟩ := Order.exists_cof_eq (Index κ)
  have eq : #(Index κ.ord.cof) = #s := (mk_ord_toType _).trans
    ((Ordinal.cof_toType _).symm.trans e.symm)
  obtain ⟨b⟩ := Cardinal.eq.mp eq
  refine ⟨fun i => b i,fun x => ?_⟩
  obtain ⟨y,m,k⟩ := h x
  exact ⟨y,⟨b.symm ⟨y,m⟩,by simp⟩,k⟩

theorem upper_surjects (s : Surjects P (Index ρ) (Index κ.ord.cof)) : Upper P κ ρ := by
  obtain ⟨g,h⟩ := cofinal_map κ
  obtain ⟨f,F⟩ := s
  let G (i : Index ρ) (x : Index κ) := ⨆ j : {j // g j = x}, f i j.val
  refine ⟨G,fun p => ⟨⟨?_,?_⟩,?_⟩⟩
  · intro i
    apply (some_at ..).mpr
    intro q k
    obtain ⟨r,l,j,a⟩ := (some_at ..).mp ((F p).1 i) q k
    exact ⟨r,l,g j,(some_at ..).mpr fun u v => ⟨u,le_rfl,⟨j,rfl⟩,Value.down _ v a⟩⟩
  · intro q _ i x y a b
    obtain ⟨r,k,j,m⟩ := (some_at ..).mp a q le_rfl
    obtain ⟨t,d,l,n⟩ := (some_at ..).mp b r k
    exact j.property.symm.trans ((congrArg g ((F t).2.1 i _ _ (Value.down _ d m) n)).trans l.property)
  intro x q _
  obtain ⟨_,⟨j,rfl⟩,l⟩ := h x
  obtain ⟨r,e,i,m⟩ := (some_at ..).mp ((F q).2.2 j) q le_rfl
  exact ⟨r,e,i,g j,l,(some_at ..).mpr fun u v => ⟨u,le_rfl,⟨j,rfl⟩,Value.down _ v m⟩⟩

theorem upper (P : Type) [Preorder P] (κ : K) : Upper P κ κ.ord.cof := by
  apply upper_surjects
  exact ⟨fun i j => Value.const _ (i = j),fun _ =>
    ⟨fun i => (some_at ..).mpr fun q _ => ⟨q,le_rfl,i,rfl⟩,
      fun _ _ _ a b => Eq.trans (Eq.symm a) b,
      fun j => (some_at ..).mpr fun q _ => ⟨q,le_rfl,j,rfl⟩⟩⟩

theorem cc_lower (inf : ℵ₀ ≤ κ) (cc : ChainCondition θ P) (le : θ ≤ κ.ord.cof) :
    Lower P κ κ.ord.cof := by
  intro α lt f p fn co
  let s (i) := {y | ∃ q ≤ p, (f i y).atCond q}
  have sm (i) : #(s i) < κ.ord.cof := by
    choose q hq a using fun j : s i => j.property
    by_contra! l
    obtain ⟨x,y,ne,r,rx,ry⟩ := cc.many q (le.trans l)
    exact ne (Subtype.ext (fn.single r (rx.trans (hq x)) i _ _
      (Value.down _ rx (a x)) (Value.down _ ry (a y))))
  have large : IsCofinal (⋃ i, s i) := by
    intro x
    obtain ⟨q,k,i,y,l,a⟩ := co x p le_rfl
    exact ⟨y,mem_iUnion.mpr ⟨i,q,k,a⟩,l⟩
  have rg := isRegular_cof (isSuccLimit_ord inf)
  have al := (mk_toType α).trans_lt (lt_ord.mp lt)
  have bound : #(⋃ i, s i) < κ.ord.cof :=
    mk_iUnion_le_sum_mk.trans_lt ((sum_le_mk_mul_iSup _).trans_lt
      (mul_lt_of_lt rg.aleph0_le al (iSup_lt_of_lt_cof_ord (al.trans_le rg.le_cof_ord) sm)))
  exact bound.not_ge ((Ordinal.cof_toType _).symm.le.trans (Order.cof_le large))


theorem trace_lower (h : Local.Traces P) (cf : ℵ₀ < κ.ord.cof) : Lower P κ ℵ₁ := by
  intro α lt f p fn co
  have : Countable α.ToType := mk_le_aleph0_iff.mp
    (lt_aleph_one_iff.mp ((mk_toType α).trans_lt (lt_ord.mp lt)))
  obtain ⟨q,l,t,e⟩ := graphs h f p fn
  let s (i) := Prod.snd '' (t i).val
  have sm : (⋃ i, s i).Countable :=
    Set.countable_iUnion fun i => (le_aleph0_iff_set_countable.mp (t i).property).image _
  have large : IsCofinal (⋃ i, s i) := by
    intro x
    obtain ⟨r,k,i,y,b,a⟩ := co x q l
    obtain ⟨_,_,d,m,_⟩ := (e i y _ k).mpr a r le_rfl
    exact ⟨y,mem_iUnion.mpr ⟨i,(d,y),m,rfl⟩,b⟩
  exact cf.not_ge ((Ordinal.cof_toType _).symm.le.trans
    ((Order.cof_le large).trans (le_aleph0_iff_set_countable.mpr sm)))

def finalCof (θ κ : K) : K := if κ.ord.cof < θ then ℵ₁ else κ.ord.cof

theorem collapsed (h : Local.Traces P) (cc : ChainCondition θ P)
    (s : SecondUncountable P θ) (inf : ℵ₀ ≤ κ) (cf : ℵ₀ < κ.ord.cof) :
    CofIn P κ (finalCof θ κ) := by
  unfold finalCof
  split
  · rename_i lt
    exact ⟨trace_lower h cf,upper_surjects (s.collapse _
      ((isRegular_cof (isSuccLimit_ord inf)).ord_pos) (ord_lt_ord.mpr lt))⟩
  rename_i le
  exact ⟨cc_lower inf cc (not_lt.mp le),upper _ _⟩

theorem ccc_keeps (h : CCC P) (inf : ℵ₀ ≤ κ) (cf : ℵ₀ < κ.ord.cof) :
    CofIn P κ κ.ord.cof :=
  ⟨cc_lower inf (ChainCondition.ccc_iff.mpr h) (aleph_one_le_iff.mpr cf),upper _ _⟩

theorem mu_fixed (hi : ℵ₁ < θ) (cf : κ.ord.cof = ℵ₁) : finalCof θ κ = ℵ₁ := by
  simp [finalCof,cf,hi]

theorem prep_keeps (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (ℵ_ 2) P)
    (inf : ℵ₀ ≤ κ) (cf : ℵ₀ < κ.ord.cof) : CofIn P κ κ.ord.cof := by
  refine ⟨?_,upper _ _⟩
  rcases (aleph_one_le_iff.mpr cf).eq_or_lt with e|l
  · rw [← e]
    exact trace_lower (closed_traces cl) cf
  apply cc_lower inf cc
  rw [← succ_mu]
  exact Order.succ_le_of_lt l

end
end Neutral.Target
