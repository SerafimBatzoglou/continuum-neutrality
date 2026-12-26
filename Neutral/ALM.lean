import Neutral.Dependency
/-! ALM Definitions 2.1 and 2.2 and Proposition 2.3.
The two published Pi2 sentences are external inputs. For the first we
use only its witnesses at infinite limit cuts and the agreement statement
immediately before Definition 2.1. We keep ALM's own transitive-closure
code for restrictions of functions, separately from Moore's key codes. -/
namespace Neutral.ALM
open Moore Moore.Reading Moore.Syntax Ordinal Cardinal Set Logic
open scoped Classical
noncomputable section

abbrev V := ZFSet.{0}

def link (r : Word) (i j : ℕ) : Prop := r (2^(i+1) * (2*j+1)) = true

def transitive (r : Word) (e : ℕ → V) : Prop :=
  ∀ j x, x ∈ e j ↔ ∃ i, link r i j ∧ e i = x

theorem same {r : Word} {e d : ℕ → V} (p : transitive r e) (q : transitive r d) :
    e = d := by
  have eq (x : V) : ∀ i, e i = x → e i = d i := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro i h
      apply ZFSet.ext
      intro z
      rw [p i z,q i z]
      refine exists_congr fun j => and_congr_right fun k => ?_
      have l : e j ∈ x := h ▸ (p i (e j)).mpr ⟨j,k,rfl⟩
      rw [ih _ l j rfl]
  exact funext (fun i => eq _ i rfl)

def mark (g : Key) (i : I) : V :=
  (if i ∈ g then (1 : Ordinal.{0}) else 0).toZFSet

def graph (g : Key) (δ : I) (x : V) : Prop :=
  ∃ i < δ, x = ZFSet.pair i.toOrd.val.toZFSet (mark g i)

def presents (r : Word) (g : Key) (δ : I) : Prop :=
  ∃ e : ℕ → V, transitive r e ∧
    ∀ x, graph g δ x ↔ ∃ i, r (2*i+1) = true ∧ e i = x

theorem decode {r : Word} {g h : Key} {δ i : I} (a : presents r g δ)
    (b : presents r h δ) (l : i < δ) : i ∈ g ↔ i ∈ h := by
  obtain ⟨e,p,u⟩ := a
  obtain ⟨d,q,v⟩ := b
  have E := same p q
  subst d
  obtain ⟨j,_,t⟩ := (v _).mpr ((u _).mp ⟨i,l,rfl⟩)
  obtain ⟨f,m⟩ := ZFSet.pair_inj.mp t
  have ij : i = j := ToType.mk.symm.injective (Subtype.ext (toZFSet_injective f))
  subst j
  have e := toZFSet_injective m
  by_cases a : i ∈ g <;> by_cases b : i ∈ h <;> simp [a,b] at e ⊢

/-- The external ALM data refer to the original formulas. Cofinal agreement
is a weakening of the club agreement in the manuscript, intersecting with
the club of nonzero limit ordinals. -/
structure Inputs (a b : Claim) where
  codes : LadderTable → Address → Stream → Prop
  psiOne : a.TrueIn → ∀ C, GoodLadder C → ∀ g : Key, ∃ i f,
    codes C i f ∧ ∀ δ, AtLimit δ → presents (f δ) g δ
  agreement : ∀ C, GoodLadder C → ∀ i f h, codes C i f → codes C i h →
    ∀ k, ∃ δ > k, AtLimit δ ∧ f δ = h δ
  prop23 : a.TrueIn → b.TrueIn → Cardinal.continuum.{0} = 2 ^ ℵ₁

variable {a b : Claim} (M : Inputs a b)
include M

theorem count (ha : a.TrueIn) : (2 : Cardinal.{0}) ^ ℵ₁ = ℵ_ 2 := by
  obtain ⟨C,g⟩ := ladder_exists
  choose i f d p using M.psiOne ha C g
  have inj : Function.Injective i := by
    intro s t e
    ext k
    obtain ⟨δ,l,h,u⟩ := M.agreement C g (i t) (f s) (f t) (e ▸ d s) (d t) k
    exact decode (u ▸ p s δ h : presents (f t δ) s δ) (p t δ h) l
  have u := mk_le_of_injective inj
  rw [Key,mk_set,Branches.level_card,address_card] at u
  have w := Order.succ_le_of_lt (Cardinal.cantor (ℵ₁ : Cardinal.{0}))
  rw [Cardinal.succ_aleph,one_add_one_eq_two] at w
  exact le_antisymm u w

theorem pair (p : Holds (first a).sentence) (q : Holds (second b).sentence) :
    Cardinal.continuum.{0} = ℵ_ 2 := by
  change (first a).TrueIn at p
  change (second b).TrueIn at q
  simp only [first,second,leftSentence,rightSentence,Claim.conjunction_ok,
    Claim.disjunction_ok,phi_ok,psi_ok,noch_ok,Dependency.d_ok,Pred.u_ok] at p q
  rcases p with ha|⟨u,d⟩ <;> rcases q with ⟨hb,v⟩|⟨s,n⟩
  · exact (M.prop23 ha hb).trans (count M ha)
  · exact le_antisymm ((Cardinal.power_le_power_left two_ne_zero
      (aleph0_le_aleph 1)).trans (count M ha).le) (lower n)
  · exact le_antisymm (mixed_upper d v) u.lower
  · exact Moore.exact_fixed u s

end
end Neutral.ALM
