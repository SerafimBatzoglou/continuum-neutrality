import PaperII.ProductValues

/-! # The actual continuum after a change of index

R lists all names for reals at μ = κ^ω in the ground. The product
still admits that list, and Y supplies a surjection onto its indices
from κ. We retain κ distinct reals from R. -/
namespace PaperII.Product
open Cardinal Continuum Preparation Value Set SmallName SmallName.Internal
open Moore Moore.Iteration Neutral
noncomputable section
variable {θ κ μ : Cardinal.{0}} {Y R : Type} [Preorder Y] [Preorder R]

theorem shrink_power (hi : ℵ₀ ≤ κ) (l : Target.OmegaList Y κ) :
    Surjects Y (Index κ) (Index (κ ^ ℵ₀)) := by
  obtain ⟨Z,sz,G,cov⟩ := l
  obtain ⟨e⟩ := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  have card : #(Index (κ ^ ℵ₀)) = #(Index ℵ₀ → Index κ) := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType,mk_ord_toType]
  obtain ⟨f⟩ := Cardinal.eq.mp card
  obtain ⟨x⟩ := Index.nonempty hi
  let D (j : Index κ) (a : Index (κ ^ ℵ₀)) (p : Y) := ∃ z, e z = j ∧
    ∀ i y, ∀ q ≤ p, (G z i y).atCond q ↔ y = f a i
  apply from_partial (f.symm (fun _ => x)) D
  · rintro _ _ p q l ⟨z,rfl,w⟩
    exact ⟨z,rfl,fun i y r k => w i y r (k.trans l)⟩
  · rintro _ a b p ⟨z,rfl,w⟩ ⟨t,h,u⟩
    obtain rfl := e.injective h
    apply f.injective
    exact funext fun i => (u i _ p le_rfl).mp ((w i _ p le_rfl).mpr rfl)
  intro p a
  obtain ⟨q,k,z,g⟩ := cov (fun i y => Value.const Y (y = f a i)) p
    ⟨fun i => (some_at ..).mpr fun t _ => ⟨t,le_rfl,f a i,rfl⟩,
      fun _ _ _ _ _ hx hy => Eq.trans hx (Eq.symm hy)⟩
  exact ⟨q,k,e z,z,rfl,g⟩

theorem shorten (d : Surjects Y (Index κ) (Index μ))
    (l : Enumerates Y ℵ₀ μ) : Enumerates Y ℵ₀ κ := by
  obtain ⟨f,g⟩ := d
  obtain ⟨F,h⟩ := l
  refine ⟨fun i x => ⨆ j, f i j ⊓ F j x,?_⟩
  intro X p
  obtain ⟨q,k,j,w⟩ := h X p
  obtain ⟨r,a,i,b⟩ := (some_at ..).mp ((g q).2.2 j) q le_rfl
  refine ⟨r,a.trans k,i,fun x t e => ?_⟩
  rw [← w x t (e.trans a)]
  constructor
  · intro u
    apply Value.regular
    intro s v
    obtain ⟨z,y,j',m⟩ := (some_at ..).mp u s v
    obtain ⟨n,o⟩ := (inf_at ..).mp m
    obtain rfl := (g z).2.1 i _ _ n (Value.down _ (y.trans (v.trans e)) b)
    exact ⟨z,y,o⟩
  intro u
  exact (le_iSup (fun j => f i j ⊓ F j x) j) t
    ((inf_at ..).mpr ⟨Value.down _ e b,u⟩)

theorem separate (a : κ ≤ μ) (d : SeparateReals R μ) : SeparateReals (Y × R) κ := by
  obtain ⟨f,g⟩ := d
  obtain ⟨e⟩ := (le_def _ _).mp (((mk_ord_toType _).le.trans a).trans_eq (mk_ord_toType _).symm)
  refine ⟨fun i n => BooleanTest.pull (right Y R) (f (e i) n),?_⟩
  intro p i j n
  obtain ⟨r,l,x,b,c⟩ := g p.2 (e i) (e j) (fun eq => n (e.injective eq))
  exact ⟨(p.1,r),⟨le_rfl,l⟩,x,b,fun q k => c q.2 k.2⟩

theorem value [Nonempty R] (up : Enumerates R ℵ₀ κ) (lo : SeparateReals R κ) :
    PhiTree.Boolean.continuumEq R κ = ⊤ := by
  obtain ⟨F,g⟩ := lo
  let A := Coordinates.ord R (ℵ₀ : Cardinal.{0}).ord
  let b (i : Index κ) := A.write (F i)
  simp only [PhiTree.Boolean.continuumEq,compare_upper up,top_inf_eq]
  rw [ground_eq]
  apply compare_lower _ _ b
  · intro i p
    rw [ground_eq]
    exact A.power _ _
  · intro i j p eq
    by_contra ne
    obtain ⟨q,l,n,a,b'⟩ := g p i j ne
    rw [← congrFun (A.trace_write (F i)) n] at a
    rw [← congrFun (A.trace_write (F j)) n] at b'
    exact b' _ le_rfl (mem_subst (eq_refl _ _) (Value.down _ l eq) a)

/-- A ground target witnessed with the actual list and separated
family of reals. No size bound on the forcing is needed. -/
structure Wide (R : Type) [Preorder R] [Nonempty R] (θ μ : Cardinal.{0}) (a : Logic.Claim) : Prop where
  frame : CHDom.Frame R θ
  upper : Enumerates R ℵ₀ μ
  lower : SeparateReals R μ
  sentence : Boolean.Forces R a

def AtIndex (θ : Cardinal.{0}) (η : Ordinal.{0}) (a : Logic.Claim) : Prop :=
  ∃ (S : Type) (_ : Preorder S) (_ : Nonempty S) (κ : Cardinal.{0}),
    SecondUncountable S θ ∧ Preserved S κ ∧ Position.Indexed S ℵ₀ κ η ∧ Realizes S a κ

def Above (θ : Cardinal.{0}) (a : Logic.Claim) : Prop :=
  ∀ μ, θ < μ → μ ^ ℵ₀ = μ → ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Wide R θ μ a

theorem at_index {η : Ordinal.{0}} {a : Logic.Claim} (h : θ.IsInaccessible)
    (w : Above θ a) (adm : Target.Admissible η) (gt : 2 < η) :
    AtIndex θ η a := by
  obtain ⟨β,_,_,Y,ord,ne,κ,s,_,final⟩ := Position.adjustedPosition h adm gt
  have k : κ ≤ κ ^ ℵ₀ := self_le_power κ one_le_aleph0
  obtain ⟨R,order,inhabited,b⟩ := w _ (s.high.trans_le k)
    (by rw [← Cardinal.power_mul,aleph0_mul_aleph0])
  have reg : RegularHeight θ := ⟨h.isRegular,h.aleph0_lt⟩
  have sec := identify reg s.closed b.frame
  have onto : Function.Surjective (Projection.left Y R).proj := by
    obtain ⟨r⟩ := inhabited
    exact fun y => ⟨(y,r),rfl⟩
  obtain ⟨kept,index⟩ := final _ (Projection.left Y R) onto (quotient reg s.closed b.frame.chain) sec
  obtain ⟨_,top⟩ := s.greatest
  refine ⟨Y × R,inferInstance,inferInstance,κ,sec,kept,index,
    transfer h s.closed top b.frame sec b.sentence,?_⟩
  have cover := shrink_power (h.aleph0_lt.trans s.high).le s.list
  exact value (shorten (Long.carry_surj (Projection.left Y R) cover)
    (list_transfer reg s.closed b.frame.chain b.upper)) (separate k b.lower)

end
end PaperII.Product
