import Neutral.Mixture
/-! A surjection locally assigned by the named stage gives a
surjection on its full two-step presentation. -/
namespace Neutral.Long.Mix
open Moore Continuum Cardinal Set
open Moore.Iteration (Surjects from_partial)
open scoped Classical
noncomputable section
variable {P X I Y E : Type} [Preorder P]

structure Assignment (A : System P X) (I Y : Type) where
  bit : X → I → Y → Value P
  single : ∀ x i y z p, (bit x i y).atCond p → (bit x i z).atCond p → y = z
  down : ∀ x z i y p, (A.le z x).atCond p → (bit x i y).atCond p → (bit z i y).atCond p
  dense : ∀ x y p, ∃ q ≤ p, ∃ z i, (A.le z x).atCond q ∧ (bit z i y).atCond q

variable {A : System P X}

namespace Assignment
variable (d : Assignment A I Y) (c : Coding A E)

def sets (i : I) (y : Y) (u : P × Option E) :=
  ∀ p ≤ u.1, ∀ x, ((c.name u.2).val x).atCond p → (d.bit x i y).atCond p

include d in
theorem flatten [Nonempty Y] : @Surjects _ c.order I Y := by
  let _ := c.order
  apply from_partial (Classical.arbitrary Y) (d.sets c)
  · intro i y u v l s p k z t
    apply Value.regular
    intro q a
    obtain ⟨r,b,x,g⟩ := (c.name u.2).total q
    have m := b.trans a
    exact ⟨r,b,d.down _ _ _ _ _ (l.2 _ (m.trans k) _ _ (Value.down _ m t) g)
      (s _ (m.trans (k.trans l.1)) _ g)⟩
  · intro i y z u h k
    obtain ⟨p,l,x,g⟩ := (c.name u.2).total u.1
    exact d.single _ i y z _ (h p l x g) (k p l x g)
  intro u y
  obtain ⟨p,l,x,g⟩ := (c.name u.2).total u.1
  obtain ⟨q,b,z,i,t,m⟩ := d.dense x y p
  obtain ⟨e,h⟩ := c.full (Name.pure z)
  refine ⟨(q,e),⟨b.trans l,?_⟩,i,?_⟩
  · intro r k j w a v
    change ((c.name e).val j).atCond r at a
    rw [h] at a
    cases (show z = j from a)
    cases (c.name u.2).single _ x w (Value.down _ (k.trans b) g) v
    exact Value.down _ k t
  intro r k j a
  change ((c.name e).val j).atCond r at a
  rw [h] at a
  cases (show z = j from a)
  exact Value.down _ k m

end Assignment
end
end Neutral.Long.Mix
