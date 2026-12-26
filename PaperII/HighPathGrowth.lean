import PaperII.HighPathCap

/-!
# Local growth of the compact chain

The guard included in the first new node controls every intervening
node up to the chosen last one. A witness for this implication only
has to be found densely. No maximum of the old domain is specified in
the final statement.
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

def Gap (A : Rel P c) (p : P) (i : I) := ∀ q ≤ p, ∀ X, ¬ A q i X

theorem Gap.lower (h : Gap A p i) (l : q ≤ p) : Gap A q i :=
  fun _ k => h _ (k.trans l)

theorem Gap.lt (l : Spine K A) (h : Gap A p j) (g : A p i X) : i < j := by
  by_contra! v
  obtain rfl|e := eq_or_lt_of_le v
  · exact h _ le_rfl _ g
  obtain ⟨q,k,Z,z⟩ := l.fill g _ e
  exact h q k Z z

theorem Last.gap (h : Last A p i X) (l : i < j) : Gap A p j :=
  fun _ k _ e => l.not_ge (h.bound _ k _ _ e)

theorem Last.rise (l : Core d A) (h : Last A p i X) (g : Gap A p j) : i < j :=
  g.lt l.toSpine h.atIndex

variable {z : c.ToType} {n : ℕ}

/-- A positive stage, possibly following countably many
intermediate nodes, together with its guard at the upper trace. -/
structure Growth (x y : Path d) (p : P) (z : c.ToType)
    (Y : Set c.ToType) (n : ℕ) : Prop where
  more : Ext y.node x.node p
  last : ∃ j Z, Last y.node p j Z ∧ Gap x.node p j ∧ z ∈ Z ∧ Z ⊆ Y
  writes : ∀ q ≤ p, ∀ i X, y.node q i X → Gap x.node q i → (d.test Y n X).atCond q

theorem Growth.move {x' y' : Path d} (g : Growth x y p z Y n) (k : q ≤ p)
    (a : Ext x'.node x.node q) (b : Ext x.node x'.node q)
    (u : Ext y'.node y.node q) (v : Ext y.node y'.node q) : Growth x' y' q z Y n := by
  obtain ⟨i,X,w,o,e,c⟩ := g.last
  refine ⟨u.chain ((g.more.lower k).chain b),
    ⟨i,X,⟨u q le_rfl _ _ (y.laws.down k w.atIndex),?_⟩,?_,e,c⟩,?_⟩
  · exact fun t l j Z h => w.bound _ (l.trans k) j Z (v t l _ _ h)
  · exact fun t l Z h => o _ (l.trans k) _ (b t l _ _ h)
  intro r m j Z h f
  exact g.writes r (m.trans k) j Z (v r m j Z h) (fun t l W w => f t l _ (a t (l.trans m) _ _ w))

theorem Growth.ahead (g : Growth x y p z Y n) (h : x.node p i X) :
    Ahead a b X Y := by
  obtain ⟨j,Z,w,o,_,c⟩ := g.last
  exact (y.laws.strict (g.more _ le_rfl _ _ h) w.atIndex (o.lt x.laws.toSpine h)).widen c

theorem Spine.index_le (s : Spine K A) (h : A p i X) : i.toOrd.val ≤ otp X ω₁ := by
  induction i using (show WellFounded ((· < ·) : I → I → Prop) from wellFounded_lt).induction generalizing p X with
  | h i ih =>
    by_contra! m
    let j := Check.index (otp X ω₁)
    have v : j.toOrd.val = otp X ω₁ := Check.index_val (s.shape h).initial.1
    have l : j < i := (ToType.mk.symm.lt_iff_lt).mp (show j.toOrd.val < i.toOrd.val from
      v.trans_lt m)
    obtain ⟨q,k,Z,z⟩ := s.fill h _ l
    exact (s.strict z (s.down k h) l).height.not_ge (v ▸ ih j l z)

end Strand
end NamedGame

end
end PaperII.HighPath
