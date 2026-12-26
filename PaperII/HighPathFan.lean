import PaperII.HighPathHot

/-!
# Arbitrarily large finite residual antichains
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

theorem lifted (t : Traces P) {B : Family (Cond P Y) X} (d : Down B) (h : Large A p)
    (m : ∀ q ≤ p, ∀ x, A q x → ∃ r : Cond P Y, r.stem ≤ q ∧ B r x) :
    ∃ r : Cond P Y, r.stem ≤ p ∧ Large B r := by
  by_contra! n
  let D := {r : Cond P Y | r.stem ≤ p ∧ ∃ s : Set X, s.Countable ∧
    ∀ t ≤ r, ∀ x, B t x → x ∈ s}
  obtain ⟨L,b,k,w⟩ := antichain D
  obtain ⟨q,l,S,c,u⟩ := relative t L k p
  have : Countable ↥(L ∩ S) := (c.mono inter_subset_right).to_subtype
  choose C g v using fun r : ↥(L ∩ S) => (b r.property.1).2
  obtain ⟨a,j,x,y,z⟩ := h q l (⋃ r, C r) (countable_iUnion g)
  obtain ⟨r,i,e⟩ := m a (j.trans l) x y
  obtain ⟨s,o,f⟩ := bounded (n r (i.trans (j.trans l)))
  obtain ⟨v',k',a',j',l'⟩ := w s ⟨o.1.trans (i.trans (j.trans l)),f⟩
  have b' := u v' k' ⟨a'.stem,j'.1.trans (o.1.trans (i.trans j)),l'.1⟩
  exact z (mem_iUnion.mpr ⟨⟨v',k',b'⟩,v _ a' l' x (d (j'.trans o) e)⟩)

section
variable {V : Input P} {L : Listing P} {B : Family P Node}

theorem rare_id (B : Family P Node) (p : P) : Rare B p id := by
  intro q _ y h
  obtain ⟨_,_,x,⟨_,e⟩,n⟩ := h q le_rfl {y} (countable_singleton _)
  exact n e

theorem peel (t : Traces P) (v : TreeLaw V) (l : Complete V L)
    (h : Large B p) (d : Down B) (a : ∀ q ≤ p, ∀ x, B q x → Survives V L q x) :
    ∃ q ≤ p, ∃ x, B q x ∧ Large (fun r y => B r y ∧ Far V r x y ∧ Far V r y x) q := by
  obtain ⟨q,k,x,y,f,g,i,j⟩ := Forest.split t v l h d (rare_id B p) a
  have pick : ∃ s ≤ q, ∃ z, B s z ∧ Large (fun r w => B r w ∧ Far V r z w) s := by
    by_cases b : Large (fun r w => B r w ∧ Rel V r x w) q
    · refine ⟨q,le_rfl,y,g,b.mono ?_⟩
      intro r m w n
      refine ⟨n.1,?_⟩
      intro u z e
      rcases le_total x.1 y.1 with c|c
      · exact i u (z.trans m) (v.compare (n.2.down z) e c)
      exact j u (z.trans m) (v.compare e (n.2.down z) c)
    obtain ⟨s,r,u⟩ := (h.lower k).cut (B := fun r w => Rel V r x w) d b
    exact ⟨s,r,x,d r f,u⟩
  obtain ⟨s,r,z,b,w⟩ := pick
  obtain ⟨u,m,n⟩ := avoid_lower t v w (fun _ _ _ k l => ⟨d k l.1,l.2.lower k⟩)
    (rare_id _ _) z
  exact ⟨u,m.trans (r.trans k),z,d m b,n.mono (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩)⟩

theorem fan (t : Traces P) (v : TreeLaw V) (l : Complete V L)
    (n : ℕ) (h : Large B p) (d : Down B)
    (a : ∀ q ≤ p, ∀ x, B q x → Survives V L q x) :
    ∃ q ≤ p, ∃ S : Finset Node, S.card = n ∧ (∀ x ∈ S, B q x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Far V q x y := by
  induction n generalizing p B with
  | zero => exact ⟨p,le_rfl,∅,by simp⟩
  | succ n ih =>
    obtain ⟨q,k,x,e,m⟩ := peel t v l h d a
    obtain ⟨r,g,S,c,w,z⟩ := ih m
      (fun _ _ _ k m => ⟨d k m.1,m.2.1.lower k,m.2.2.lower k⟩)
      (fun _ j _ m => a _ (j.trans k) _ m.1)
    have y : x ∉ S := fun i =>
      (w x i).2.1 r le_rfl (v.refl (a r (g.trans k) _ (d g e)).1)
    refine ⟨r,g.trans k,insert x S,by rw [Finset.card_insert_of_notMem y,c],?_,?_⟩
    · intro j b
      rcases Finset.mem_insert.mp b with rfl|u
      · exact d g e
      exact (w j u).1
    intro j b i f o
    rcases Finset.mem_insert.mp b with rfl|u <;> rcases Finset.mem_insert.mp f with rfl|s
    · exact (o rfl).elim
    · exact (w i s).2.1
    · exact (w j u).2.2
    exact z j u i s o
end

end Rain

end
end PaperII.HighPath
