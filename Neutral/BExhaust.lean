import Neutral.BCone
/-! A path has cofinally many nodes of one color below a refinement.
The ccc is used to find a common cone of possible high nodes. -/
namespace Neutral.BName
open Moore Moore.Branches Moore.PhiTree Set
open Continuum (Value CCC)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {T : Input P}
  {f : P → Node → ℕ → Prop} {p q : P} {t x y z : Node} {n : ℕ}
open Moore.Fiber

theorem uncountableColor (g : Level → ℕ) : ∃ n, ¬ {i | g i = n}.Countable := by
  by_contra! h
  have := level_uncountable
  exact not_countable_univ ((countable_iUnion h).mono fun i _ => mem_iUnion.mpr ⟨g i,rfl⟩)

theorem captures (cc : CCC P) (B : BColor T f) (b : P) (D : Decision P) (path : Path T b D) :
    ∃ p ≤ b, ∃ t, ∀ q ≤ p, ∀ x, D q x → Reaches T f t q x := by
  have pick (i : Level) : ∃ p ≤ b, ∃ x : Node, x.1 = i ∧ D p x ∧ ∃ n, f p x n := by
    obtain ⟨q,l,y,e,d⟩ := path.dense b le_rfl i
    obtain ⟨r,k,n,m⟩ := B.dense q y
    exact ⟨r,k.trans l,y,e,path.down l k d,n,m⟩
  choose s bnd x e u n a using pick
  obtain ⟨m,sm⟩ := uncountableColor n
  let A := {i | n i = m}
  have : Uncountable A := subtype_uncountable sm
  obtain ⟨d,h⟩ := large_cone cc (fun i : A => s i.val)
  have high (p) (l : p ≤ d) (j : Level) :
      ∃ q ≤ p, ∃ z : Node, j ≤ z.1 ∧ D q z ∧ f q z m ∧ q ≤ b := by
    have lrg := h p l
    have small : (Subtype.val ⁻¹' Iic j : Set A).Countable :=
      (segment_countable j).preimage Subtype.val_injective
    obtain ⟨i,v,w⟩ := not_subset.mp (fun e => lrg (small.mono e))
    obtain ⟨q,g,k⟩ := v
    have h' : n i.val = m := i.property
    exact ⟨q,g,x i.val,((lt_of_not_ge (show ¬ i.val ≤ j from w)).le.trans_eq (e _).symm),
      path.down (bnd _) k (u _),B.down k (h' ▸ a _),k.trans (bnd _)⟩
  obtain ⟨p,l,t,_,g,v,k⟩ := high d le_rfl Syntax.firstLimit
  refine ⟨p,k,t,fun q r y u' w z i => ?_⟩
  obtain ⟨d',e',x',o,m',a',_⟩ := high w (z.trans (r.trans l)) (max (max i t.1) y.1)
  obtain ⟨ij,yj⟩ := max_le_iff.mp o
  obtain ⟨i',tj⟩ := max_le_iff.mp ij
  have a := e'.trans (z.trans r)
  have e := a.trans k
  exact ⟨d',e',x',i',⟨path.chain e (path.down k a g) m' tj,m,B.down a v,a'⟩,
    path.chain e (path.down (r.trans k) (e'.trans z) u') m' yj⟩

def entries (e : Level ≃ Node) (T : Input P) (f : P → Node → ℕ → Prop) :
    Listing P := fun i => Reaches T f (e i)

theorem exhaustive (cc : CCC P) (u : TreeLaw T) (B : BColor T f) (e : Level ≃ Node) :
    Complete T (entries e T f) where
  entry _ _ _ a := Reaches.path u B a
  cover b D d := by
    obtain ⟨p,l,t,h⟩ := captures cc B b D d
    exact ⟨p,l,e.symm t,by rw [entries,e.apply_symm_apply]; exact h⟩

end
end Neutral.BName
