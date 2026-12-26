import Neutral.Parts
/-! Stages over a prefix may have condition labels with an order
that depends on the generic. Use all Boolean names for labels. -/
namespace Neutral.Long.Mix
open Moore Continuum Cardinal Set
open Moore.Iteration (Surjects from_partial)
open scoped Classical
noncomputable section
variable {P X I Y E : Type} [Preorder P]

structure Name (P X : Type) [Preorder P] where
  val : X → Value P
  single : ∀ p x y, (val x).atCond p → (val y).atCond p → x = y
  total : ∀ p, ∃ q ≤ p, ∃ x, (val x).atCond q

namespace Name

def pure (x : X) : Name P X where
  val y := Value.const P (x = y)
  single _ _ _ u v := (show x = _ from u).symm.trans v
  total p := ⟨p,le_rfl,x,rfl⟩

def graph (n : Name P X) : Set (P × X) := {p | (n.val p.2).atCond p.1}

theorem count : #(Name P X) ≤ #(Set (P × X)) := by
  apply mk_le_of_injective (f := graph)
  rintro ⟨f,u,t⟩ ⟨g,v,w⟩ e
  have l : f = g := by
    funext x
    exact Value.ext fun p => Set.ext_iff.mp e (p,x)
  cases l
  rfl

end Name

structure System (P X : Type) [Preorder P] where
  le : X → X → Value P
  top : X
  high : ∀ x p, (le x top).atCond p
  refl : ∀ x p, (le x x).atCond p
  trans : ∀ x y z p, (le x y).atCond p → (le y z).atCond p → (le x z).atCond p

structure Coding (A : System P X) (E : Type) where
  name : Option E → Name P X
  empty : name none = Name.pure A.top
  full : Function.Surjective name

theorem code (A : System P X) (k : #(Set (P × X)) ≤ #E) :
    Nonempty (Coding A E) := by
  obtain ⟨f⟩ := (le_def _ _).mp (Name.count.trans k)
  have : Nonempty (Name P X) := ⟨Name.pure A.top⟩
  let g := Function.invFun f
  exact ⟨⟨fun e => e.elim (Name.pure A.top) g,rfl,
    fun n => ⟨some (f n),Function.leftInverse_invFun f.injective n⟩⟩⟩

variable {A : System P X}

namespace Coding
variable (c : Coding A E)

def refines (p : P) (a b : Option E) :=
  ∀ q ≤ p, ∀ x y, ((c.name a).val x).atCond q →
    ((c.name b).val y).atCond q → (A.le x y).atCond q

abbrev order : Preorder (P × Option E) where
  le u v := u.1 ≤ v.1 ∧ c.refines u.1 u.2 v.2
  le_refl p := ⟨le_rfl,fun q _ x y u v => by
    cases (c.name p.2).single q x y u v
    exact A.refl _ _⟩
  le_trans u v w l k := by
    refine ⟨l.1.trans k.1,?_⟩
    intro p t x z m n
    apply Value.regular
    intro q b
    obtain ⟨r,h,y,s⟩ := (c.name v.2).total q
    have d := h.trans b
    refine ⟨r,h,A.trans x y z r ?_ ?_⟩
    · exact l.2 r (d.trans t) _ _ (Value.down _ d m) s
    exact k.2 r (d.trans (t.trans l.1)) _ _ s (Value.down _ d n)

theorem law : Law (inferInstance : Preorder P) c.order where
  base l := l.1
  empty := by
    intro x p k
    refine ⟨k,?_⟩
    intro q _ s t _ e
    rw [c.empty] at e
    cases (show A.top = t from e)
    exact A.high _ _
  same {p q} l a := ⟨l,(c.order.le_refl (p,a)).2⟩

end Coding
end
end Neutral.Long.Mix
