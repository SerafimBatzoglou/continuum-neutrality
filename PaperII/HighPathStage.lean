import PaperII.HighPathCollapse
import PaperII.HighPathCohen

/-!
# Small finite procedures before a local request

Choose a regular cardinal above the size of the preceding order but
below the fixed capacity. The full name presentation of the Cohen
step still preserves that cardinal, although its alphabet of names
may be larger. This supplies the required strict failure of CH at
the input of the closed listing step.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Cardinal Moore.Iteration
variable {ρ κ : K}

theorem prefix_cc [Nonempty P] [Preorder X] [OrderTop X] (cc : CCC X)
    (s : #P < κ) (h : ℵ₀ < κ) :
    @ChainCondition κ _ (Named.ground P X).order := by
  let _ := (Named.ground P X).order
  intro f
  choose p k x d using fun i => (f i).2.total (f i).1
  let fiber (q : P) := {i | p i = q}
  have hit : ∃ q, ℵ₁ ≤ #(fiber q) := by
    by_contra! bad
    have u : (⋃ q, fiber q) = Set.univ := eq_univ_of_forall fun i => mem_iUnion.mpr ⟨_,rfl⟩
    have small (q) : #(fiber q) ≤ ℵ₀ := lt_aleph_one_iff.mp (bad q)
    have l := (mk_iUnion_le fiber).trans_lt
      (mul_lt_of_lt h.le s ((ciSup_le small).trans_lt h))
    rw [u,mk_univ,mk_ord_toType] at l
    exact lt_irrefl _ l
  obtain ⟨q,g⟩ := hit
  obtain ⟨i,j,n,y,a,b⟩ := (ChainCondition.ccc_iff.mpr cc).many
    (fun t : fiber q => x t.val) g
  have e : p i.val = p j.val := (show p i.val = q from i.property).trans
    (show p j.val = q from j.property).symm
  refine ⟨i.val,j.val,fun r => n (Subtype.ext r),(p i.val,Mix.Name.pure y),
    Named.pure_le (k _) (d _) a,?_⟩
  rw [e]
  exact Named.pure_le (k _) (d _) b

abbrev Added (P : Type) [Preorder P] (κ : K) := Mix.Name P (Cohen.AddReals (Index κ))
abbrev add (P : Type) [Preorder P] (κ : K) := Named.ground P (Cohen.AddReals (Index κ))

def large (P : Type) := Order.succ (max ℵ₁ #P)

theorem large_regular (P : Type) : (large P).IsRegular :=
  isRegular_succ (aleph0_lt_aleph_one.le.trans (le_max_left _ _))

theorem large_left (P : Type) : ℵ₁ < large P :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

omit [Preorder P] in
theorem large_lt (r : Weak.Room ρ) (s : #P < ρ) : large P < ρ :=
  r.next (max_lt r.high s)

structure SplitReady (P : Type) [Preorder P] (κ : K) : Prop where
  big : ℵ₁ < κ
  kept : Preparation.Preserved P κ
  many : SeparateReals P κ

theorem add_ready [Nonempty P] : @SplitReady _ (add P (large P)).order (large P) := by
  have h := aleph0_lt_aleph_one.trans (large_left P)
  have c : CCC (Cohen.AddReals (Index (large P))) :=
    Thins.ccc (Cohen.thins isRegular_aleph0 Delta.finite_roots)
  have b : #P < large P := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let _ := (add P (large P)).order
  exact ⟨large_left P,preserved_above (large_regular P) h (prefix_cc c b h) le_rfl,
    cohen_reals P _⟩

theorem add_fits (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) :
    @Weak.FitsOrder _ (add P (large P)).order ρ := by
  let _ := (add P (large P)).order
  exact r.fits (r.prod o.small (Named.size r o.small (cohen_size r (large_lt r o.small))))
    ((cohen P _ _).proper o.proper)

structure Procedure (P : Type) [Preorder P] (ρ : K) (D : Type) where
  alphabet : Type
  action : Block P alphabet
  small : #alphabet < ρ
  good : action.Good
  collapses : Nonempty D → @Surjects _ action.order (Index ℵ₁) D

namespace Procedure
variable {D : Type}

theorem fits (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (A : Procedure P ρ D) :
    @Weak.FitsOrder _ A.action.order ρ := by
  let _ := A.action.order
  exact r.fits (r.prod o.small A.small) (A.good.proper o.proper)

def append (r : Weak.Room ρ) (A : Procedure P ρ D)
    (B : @Block (P × A.alphabet) X A.action.order) (s : #X < ρ)
    (g : @Block.Good _ _ A.action.order B) : Procedure P ρ D where
  alphabet := A.alphabet × X
  action := A.action.comp B
  small := r.prod A.small s
  good := A.good.comp g
  collapses h := A.action.across B (A.collapses h)

def prepend (r : Weak.Room ρ) (A : Block P X) (s : #X < ρ) (g : A.Good)
    (B : @Procedure (P × X) A.order ρ D) : Procedure P ρ D := by
  let _ := A.order
  let _ := B.action.order
  let _ := (A.comp B.action).order
  have π : Projection (P × X × B.alphabet) ((P × X) × B.alphabet) := by
    exact {
      proj p := ((p.1,p.2.1),p.2.2)
      mono _ _ k := k
      lift _ q l := ⟨(q.1.1,q.1.2,q.2),l,le_rfl⟩ }
  exact {
    alphabet := X × B.alphabet
    action := A.comp B.action
    small := r.prod s B.small
    good := g.comp B.good
    collapses h := carry_surj π (B.collapses h) }

def collapse (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ) (s : #X < ρ) :
    Procedure P ρ D where
  alphabet := Drop.Label P (Index ℵ₁) (Option (D ⊕ X))
  action := Drop.block P _ _
  small := Drop.size r o.small ((mk_ord_toType _).trans_lt r.high) (r.opt (r.plus d s))
  good := Drop.good (Neutral.Local.of_proper o.proper)
  collapses h := by
    let _ := (Drop.block P (Index ℵ₁) (Option (D ⊕ X))).order
    have : Uncountable (Index ℵ₁) :=
      aleph0_lt_mk_iff.mp ((mk_ord_toType ℵ₁).symm ▸ aleph0_lt_aleph_one)
    apply shrink (Drop.surjects (I := Index ℵ₁) (X := Option (D ⊕ X)))
    exact mk_le_of_injective (f := fun y : D => some (Sum.inl y : D ⊕ X))
      (fun _ _ e => Sum.inl.inj (Option.some.inj e))

def random (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ) (s : #X < ρ) :
    Procedure P ρ D :=
  prepend r (add P (large P)) (Named.size r o.small (cohen_size r (large_lt r o.small)))
    (cohen _ _ _) (@collapse _ _ (add P (large P)).order _ _ r (add_fits r o) d s)

end Procedure

/-- A label for a proposed route consists of a base and a decision
table. The alphabet permits one Boolean bit at every pair of a
possible base code and a node index. -/
abbrev Tables (P : Type) [Preorder P] :=
  (Index ℵ₁ → Value P) × ((Index ℵ₁ → Value P) → Index ℵ₁ → Value P)

theorem tables_small (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) : #(Tables P) < ρ := by
  have a := o.keeps.few (Index ℵ₁) ((mk_ord_toType _).trans_lt r.high)
  exact r.prod a (r.arrow a a)

def beginning (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) {D : Type} (d : #D < ρ)
    (k : Neutral.Jobs.Kind) : Procedure P ρ D :=
  match k with
  | .compact => Procedure.collapse r o d (mk_le_aleph0.trans_lt r.lower : #Empty < ρ)
  | .zero | .wide =>
    let _ := (add P (large P)).order
    Procedure.random r o d (tables_small r (add_fits r o))

end
end PaperII.HighPath
