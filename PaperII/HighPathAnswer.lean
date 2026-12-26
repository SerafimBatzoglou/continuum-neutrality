import PaperII.HighPathWalk

/-!
# Replies to dense requests

For each possible finite guard first append a node including that
guard, then meet the dense set and decide the resulting last node.
Keep just one response on each member of a maximal prefix antichain.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

namespace Strand
open Neutral.Long
variable {d : Demand P K}
    {i j δ : I} {Z : Set c.ToType} {t r : P}

variable {A B : Rel P c} {x y : Path d}

abbrev Duo (d : Demand P K) := P × Path d
variable {e w : Duo d} {D : Set (Duo d)} {z : c.ToType} {g : Finset c.ToType}

def Dense (D : Set (Duo d)) := ∀ y, ∃ z ∈ D, (block d).order.le z y

structure Answer (e : Duo d) (D : Set (Duo d)) (z : c.ToType) (g : Finset c.ToType)
    (p : P) where
  response : Duo d
  meets : response ∈ D
  le : (block d).order.le response e
  below : p ≤ response.1
  lastIndex : I
  lastNode : Set c.ToType
  last : Last response.2.node p lastIndex lastNode
  rise : Gap e.2.node p lastIndex
  adds : z ∈ lastNode
  guard : ∀ q ≤ p, ∀ i X, response.2.node q i X → Gap e.2.node q i → ↑g ⊆ X

theorem answer (h : Dense D) (z : c.ToType) (g : Finset c.ToType) (e : Duo d)
    (p : P) (a : p ≤ e.1) : ∃ q ≤ p, Nonempty (Answer e D z g q) := by
  let S := insert z (g : Set c.ToType)
  have s : S.Countable := (g.finite_toSet.insert _).countable
  obtain ⟨q,b,r⟩ := e.2.ends p
  have start : ∃ y : Path d, Ext y.node e.2.node q ∧
      (∃ j X, Last y.node q j X ∧ Gap e.2.node q j) ∧
        ∀ t ≤ q, ∀ i W, y.node t i W → Gap e.2.node t i → S ⊆ W := by
    rcases r with v|⟨i,X,x⟩
    · obtain ⟨y,k,j,Y,l,o⟩ := v.append s
      exact ⟨y,k,⟨j,Y,l,fun _ k _ => v _ k _ _⟩,fun _ g _ _ h _ => o _ g _ _ h⟩
    obtain ⟨y,k,j,Y,m,l,o⟩ := x.append s
    exact ⟨y,k,⟨j,Y,l,x.gap m⟩,fun _ a _ _ h b =>
      o _ a _ (b.lt e.2.laws.toSpine (e.2.laws.down a x.atIndex)) _ h⟩
  obtain ⟨y,k,⟨j,X,l,u⟩,o⟩ := start
  obtain ⟨w,dw,t⟩ := h (q,y)
  have a' := t.1
  obtain ⟨r,b',r'⟩ := w.2.ends w.1
  have d' : r ≤ q := b'.trans a'
  have x' := t.2 r b' j X (y.laws.down d' l.atIndex)
  rcases r' with f|⟨i,Y,v⟩
  · exact (f _ le_rfl _ _ x').elim
  have m := v.bound _ le_rfl j X x'
  have rise : Gap e.2.node r i :=
    fun _ b _ a => (u.lower d').lower b |>.lt e.2.laws.toSpine a |>.not_ge m
  refine ⟨r,d'.trans b,⟨⟨w,dw,⟨a'.trans (b.trans a),t.2.chain (k.lower a')⟩,b',
    i,Y,v,rise,?_,?_⟩⟩⟩
  · exact (w.2.laws.sub x' v.atIndex m) (o r d' _ _ (y.laws.down d' l.atIndex)
      (u.lower d') (mem_insert _ _))
  intro r' k i' Z h g'
  have gap : j ≤ i' ∨ i' ≤ j := le_total _ _
  rcases gap with a|a
  · exact (subset_insert _ _).trans ((o r d' _ _ (y.laws.down d' l.atIndex)
      (u.lower d')).trans (w.2.laws.sub (w.2.laws.down k x') h a))
  obtain ⟨s,l,z⟩ := w.2.laws.old y.laws (t.2.lower (k.trans b'))
    (y.laws.down (k.trans d') l.atIndex) a h
  exact (subset_insert _ _).trans (o _ (l.trans (k.trans d')) _ _ z (g'.lower l))

structure Board (e : Duo d) (D : Set (Duo d)) (z : c.ToType) where
  anti : Finset c.ToType → Set P
  disjoint : ∀ g, (anti g).Pairwise Incompatible
  ans : ∀ g, ∀ p ∈ anti g, Answer e D z g p
  predense : ∀ g, ∀ t ≤ e.1, ∃ p ∈ anti g, Compatible t p

theorem board (h : Dense D) (e : Duo d) (z : c.ToType) : Nonempty (Board e D z) := by
  choose A k t o using fun g => antichain {p | Nonempty (Answer e D z g p)}
  refine ⟨⟨A,t,fun g p v => Classical.choice (k g v),?_⟩⟩
  intro g t m
  obtain ⟨q,v,r⟩ := answer h z g e t m
  obtain ⟨a,l,b,u,f⟩ := o g q r
  exact ⟨a,l,b,u.trans v,f⟩

namespace Board
variable (B : Board e D z)

def dense (g : Finset c.ToType) : Set P :=
  {t | Incompatible t e.1 ∨ ∃ p ∈ B.anti g, t ≤ p}

theorem high (g : Finset c.ToType) (t : P) : ∃ p ∈ B.dense g, p ≤ t := by
  by_cases v : Compatible t e.1
  · obtain ⟨q,k,r⟩ := v
    obtain ⟨p,u,s,j,l⟩ := B.predense g q r
    exact ⟨s,.inr ⟨p,u,l⟩,j.trans k⟩
  exact ⟨t,.inl v,le_rfl⟩

def see (g : Finset c.ToType) (t : P) : Set c.ToType :=
  {x | ∃ p, ∃ l : p ∈ B.anti g, Compatible t p ∧ x ∈ (B.ans g p l).lastNode}

def field : Field P c.ToType where
  see := B.see
  down := by
    rintro g p q k x ⟨t,l,⟨r,b,f⟩,h⟩
    exact ⟨t,l,⟨r,b.trans k,f⟩,h⟩
  small := by
    intro g p
    obtain ⟨q,b|⟨r,f,u⟩,k⟩ := B.high g p
    · refine ⟨q,k,countable_empty.mono ?_⟩
      rintro x ⟨t,l,⟨s,m,o⟩,_⟩
      have j := B.ans g t l
      exact (b ⟨s,m,o.trans (j.below.trans j.le.1)⟩).elim
    let j := B.ans g r f
    refine ⟨q,k,(j.response.2.laws.shape j.last.atIndex).small.mono ?_⟩
    rintro x ⟨t,l,⟨s,m,o⟩,w⟩
    have eq : r = t := by_contra fun v => B.disjoint g f l v ⟨s,m.trans u,o⟩
    subst t
    exact w
  live := by
    rintro g p x ⟨t,l,⟨s,m,o⟩,w⟩
    exact ⟨s,m,fun q k => ⟨t,l,⟨q,le_rfl,k.trans o⟩,w⟩⟩

theorem grows {v : p ∈ B.anti g} (l : t ≤ p)
    (s : (B.ans g p v).lastNode ⊆ Y)
    (k : ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ B.field.see g t → (d.test Y N Z).atCond t) :
    Growth e.2 (B.ans g p v).response.2 t z Y N := by
  let A := B.ans g p v
  refine ⟨A.le.2.lower (l.trans A.below),
    ⟨_,_,A.last.lower A.response.2.laws.toSpine l,A.rise.lower l,A.adds,s⟩,?_⟩
  intro q h i X a b
  have u := h.trans l
  apply Value.down _ h
  apply k _ (A.response.2.laws.shape a).initial (A.guard _ u _ _ a b)
  have sub := A.response.2.laws.sub a (A.response.2.laws.down u A.last.atIndex)
    (A.last.bound _ u _ _ a)
  exact fun _ x => ⟨p,v,⟨t,le_rfl,l⟩,sub x⟩
end Board

end Strand
end NamedGame

end
end PaperII.HighPath
