import PaperII.HighPathActive

/-!
# Simultaneous tests along a countable sequence of decisions

The common family and word may depend on the decisions. No lower
bound of the sequence in the preceding forcing is required. Once
the guard is known, a *finite* stage of the sequence suffices.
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

def DenseFrom (p : P) (D : Set P) := ∀ q ≤ p, ∃ t ≤ q, t ∈ D

structure Approx (p : P) (D : Set (Set P)) where
  point : ℕ → P
  base : ∀ n, point n ≤ p
  down : Antitone point
  meets : ∀ E ∈ D, ∃ n, point n ∈ E

theorem sequence {D : Set (Set P)} (cnt : D.Countable) (d : ∀ E ∈ D, DenseFrom p E) :
    Nonempty (Approx p D) := by
  obtain ⟨z,k⟩ := (cnt.insert Set.univ).exists_eq_range (insert_nonempty _ _)
  have h (n : ℕ) : DenseFrom p (z n) := by
    have e : z n ∈ insert Set.univ D := by rw [k]; exact mem_range_self n
    rcases e with e|e
    · rw [e]; exact fun q _ => ⟨q,le_rfl,trivial⟩
    exact d _ e
  let U := Set.Iic p
  have pick (n) (q : U) : ∃ t : U, t.val ≤ q.val ∧ t.val ∈ z n := by
    obtain ⟨t,l,o⟩ := h n _ q.property
    exact ⟨⟨t,l.trans q.property⟩,l,o⟩
  choose f hf using pick
  let W : ℕ → U := Nat.rec ⟨p,le_rfl⟩ f
  refine ⟨⟨fun n => (W n).val,fun n => (W n).property,
    antitone_nat_of_succ_le (fun n => (hf n (W n)).1),?_⟩⟩
  intro E c
  obtain ⟨n,rfl⟩ := mem_range.mp (show E ∈ range z by rw [← k]; exact .inr c)
  exact ⟨n+1,(hf n (W n)).2⟩

/-- The finite-decision property is expressed for one countable
upper node and one budget. An empty family means the tests vanish
on this branch of the decision sequence. -/
structure Demand (P : Type) [Preorder P] (K : Cuts a b c) where
  test : Set c.ToType → ℕ → Set c.ToType → Value P
  more : ∀ Y m n, m ≤ n → ∀ X p, (test Y n X).atCond p → (test Y m X).atCond p
  prepare : ∀ Y, Shape Y → ∀ n p, ∃ D, Set.Countable D ∧ (∀ E ∈ D, DenseFrom p E) ∧
    ∀ D' : Set (Set P), D ⊆ D' → ∀ s : Approx p D',
      (∃ j, ∀ Z, InitialMu Z → (test Y n Z).atCond (s.point j)) ∨
      ∃ (ι : Type) (_ : Nonempty ι) (L : ι → LadderTable) (u : ℕ → Bool), Family L a b Y ∧
        ∀ X, Ahead a b X Y → ∀ g : Finset c.ToType,
          (∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ X → ∀ i, Pass (L i) a b K.mu Z Y u) →
          ∃ j, ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ X → (test Y n Z).atCond (s.point j)

theorem respond {S : guideAt K F} (h : Active S p Y) (y : Shape Y)
    (ne : (K.dom Y).mu.Nonempty) (d : Demand P K) (n : ℕ) (l : q ≤ p) :
    ∃ r ≤ q, ∃ g : Finset c.ToType, ↑g ⊆ Y ∧
      ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ F.see g r → (d.test Y n Z).atCond r := by
  let E (i : I) := {r | ∃ t, r ≤ t ∧ ∃ ν ∈ (K.dom Y).mu, i < ν ∧
    won K F t ν ∧ InternalGuide S (t,ν) (K.dom Y)}
  obtain ⟨D,cnt,b,v⟩ := d.prepare Y y n q
  let D' := D ∪ E '' (K.dom Y).mu
  have count : D'.Countable :=
    cnt.union ((y.small.preimage (up_mono K.mu.le).injective).image E)
  have den : ∀ A ∈ D', DenseFrom q A := by
    rintro A (k|⟨i,k,rfl⟩)
    · exact b A k
    exact fun t z => h.ready i k t (z.trans l)
  obtain ⟨s⟩ := sequence count den
  rcases v D' subset_union_left s with ⟨j,w⟩|⟨T,m,L,w,e,u⟩
  · exact ⟨_,s.base j,∅,by simp,fun Z z _ _ => w Z z⟩
  let H := (e.control K y.initial).grid
  obtain ⟨x,k⟩ := ne
  obtain ⟨i,im,_,o⟩ := H.mu.high k fun j =>
    max (H.a.h j S.first.1) (max (H.b.h j S.first.2.1) (H.c.h j S.first.2.2))
  obtain ⟨j,t,f,ν,a,r,z,J⟩ := s.meets _ (Or.inr (mem_image_of_mem E im))
  have cut : Tall S ν (e.control K y.initial) := by
    intro i
    have w := (o i).trans_le (H.mu.mono i im a r.le)
    simpa only [max_lt_iff] using w
  have cl : F.closes (s.point j) Y :=
    fun g o => (F.down _ _ _ ((s.base j).trans l)).trans (h.closed g o)
  obtain ⟨X,v,g,o,u',z⟩ := canopy e y cl f J a z cut w
  obtain ⟨k,k'⟩ := u X v g z
  refine ⟨_,s.base (max j k),g,o.trans v.sub,?_⟩
  intro Z i j' f'
  exact Value.down _ (s.down (le_max_right _ _))
    (k' _ i j' (f'.trans ((F.down _ _ _ (s.down (le_max_left _ _))).trans u')))

end NamedGame

end
end PaperII.HighPath
