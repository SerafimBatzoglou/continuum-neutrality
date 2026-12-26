import PaperII.HighPathWoven

/-!
# Appending a new last node

The previous relation can be an entire directed union, with no
previous maximum. It only has to be cofinal below the index of the
new node on the prefix cone in question.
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

structure Cap (d : Demand P K) (A : Rel P c) (p : P) (δ : I) (Y : Set c.ToType) : Prop where
  old : Core d A
  shape : Shape Y
  before : ∀ t ≤ p, ∀ i X, A t i X → i < δ
  ahead : ∀ t ≤ p, ∀ i X, A t i X → Ahead a b X Y
  fill : ∀ t ≤ p, ∀ i < δ, ∃ q ≤ t, ∃ X, A q i X
  cont : Limit δ → ∀ t ≤ p, ∀ z ∈ Y, ∃ q ≤ t, ∃ i < δ, ∃ X, A q i X ∧ z ∈ X
  tail : Limit δ → ∀ t ≤ p, ∀ n, ∃ q ≤ t, ∃ i < δ,
    ∀ r ≤ q, ∀ j < δ, i < j → ∀ X, A r j X → (d.test Y n X).atCond r

theorem cap (h : Cap d A p δ Y) :
    ∃ y : Path d, Ext y.node A p ∧ Last y.node p δ Y := by
  let B : Rel P c := fun q i X => q ≤ p ∧ (A q i X ∨ (i = δ ∧ X = Y))
  have old (q) (k : q ≤ p) : Ext B A q :=
    fun _ t _ _ z => ⟨t.trans k,.inl z⟩
  have upper {q i X} (m : B q i X) : i ≤ δ := by
    rcases m with ⟨k,v|⟨rfl,_⟩⟩
    · exact (h.before _ k _ _ v).le
    exact le_rfl
  have sp : Spine K B := by
    constructor
    · rintro _ _ _ _ k ⟨g,y⟩
      exact ⟨k.trans g,y.imp_left (h.old.down k)⟩
    · rintro _ _ _ _ ⟨k,w|⟨rfl,rfl⟩⟩ ⟨_,z|⟨e,rfl⟩⟩
      · exact h.old.one w z
      · exact ((h.before _ k _ _ w).ne e).elim
      · exact ((h.before _ k _ _ z).ne rfl).elim
      rfl
    · rintro _ _ _ ⟨_,v|⟨_,rfl⟩⟩
      · exact h.old.shape v
      exact h.shape
    · intro q i j X Z x z l
      have g := l.trans_le (upper z)
      have u := x.2.resolve_right (fun e => g.ne e.1)
      rcases z.2 with v|⟨_,rfl⟩
      · exact h.old.strict u v l
      exact h.ahead _ x.1 _ _ u
    intro t j Z z i l
    obtain ⟨q,k,X,x⟩ := h.fill _ z.1 i (l.trans_le (upper z))
    exact ⟨q,k,X,old _ z.1 _ k _ _ x⟩
  have co : Core d B := by
    refine ⟨sp,?_,?_⟩
    · rintro t i Z ⟨k,v|⟨rfl,rfl⟩⟩ l z m
      · obtain ⟨q,a,j,b,X,x,e⟩ := h.old.cont v l z m
        exact ⟨q,a,j,b,X,old _ k _ a _ _ x,e⟩
      obtain ⟨q,a,j,b,X,x,e⟩ := h.cont l t k z m
      exact ⟨q,a,j,b,X,old _ k _ a _ _ x,e⟩
    rintro t i Z ⟨k,v|⟨rfl,rfl⟩⟩ l n
    · exact sp.inherit h.old (old _ k) v l n
    obtain ⟨q,a,j,b,e⟩ := h.tail l t k n
    exact ⟨q,a,j,b,fun r m j' g u X x =>
      e r m j' g u X (x.2.resolve_right (fun o => g.ne o.1))⟩
  have ends (t : P) : ∃ q ≤ t, Ends B q := by
    by_cases l : Compatible t p
    · obtain ⟨q,k,g⟩ := l
      exact ⟨q,k,.inr ⟨δ,Y,⟨g,.inr ⟨rfl,rfl⟩⟩,fun _ _ _ _ => upper⟩⟩
    exact ⟨_,le_rfl,.inl fun _ k _ _ e => l ⟨_,k,e.1⟩⟩
  refine ⟨close co ends,(sp.inc p).chain (old _ le_rfl),
    sp.inc p p le_rfl δ Y ⟨le_rfl,.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro t _ i X x
  obtain ⟨_,_,v⟩ := x _ le_rfl
  exact upper v

theorem Last.append (h : Last x.node p i X) (s : Z.Countable) :
    ∃ y : Path d, Ext y.node x.node p ∧ ∃ j Y, i < j ∧ Last y.node p j Y ∧
      ∀ t ≤ p, ∀ n, i < n → ∀ W, y.node t n W → Z ⊆ W := by
  let : NoMaxOrder I := ⟨fun i => ⟨_,Neutral.ListStep.Tower.next_high i⟩⟩
  obtain ⟨Y,b,e,g⟩ := extend_shape K (x.laws.shape h.atIndex) s
  have bad (l : Limit (Order.succ i)) : False := by
    obtain ⟨j,k,w⟩ := l.2 i (Order.lt_succ _)
    exact (Order.succ_le_of_lt k).not_gt w
  have v : Cap d x.node p (Order.succ i) Y := by
    refine ⟨x.laws,b,fun _ k _ _ w => (h.bound _ k _ _ w).trans_lt (Order.lt_succ _),
      fun t k j X w => g.shrink (x.laws.sub w (x.laws.down k h.atIndex) (h.bound _ k j X w)),
      ?_,fun l => (bad l).elim,fun l => (bad l).elim⟩
    intro t k j l
    obtain rfl|m := eq_or_lt_of_le (Order.lt_succ_iff.mp l)
    · exact ⟨_,le_rfl,X,x.laws.down k h.atIndex⟩
    exact x.laws.fill (x.laws.down k h.atIndex) j m
  obtain ⟨y,w,u⟩ := cap v
  refine ⟨y,w,_,Y,Order.lt_succ _,u,?_⟩
  intro t k n l W z
  have a := le_antisymm (u.bound _ k _ _ z) (Order.succ_le_of_lt l)
  subst n
  rwa [y.laws.one z (y.laws.down k u.atIndex)]

theorem Blank.append (h : Blank x.node p) (s : Z.Countable) :
    ∃ y : Path d, Ext y.node x.node p ∧ ∃ j Y, Last y.node p j Y ∧
      ∀ t ≤ p, ∀ n W, y.node t n W → Z ⊆ W := by
  obtain ⟨Y,b,e⟩ := thicken K.mu.le s
  obtain ⟨i,_,m⟩ := wellFounded_lt.has_min (univ : Set I)
    ⟨Moore.Syntax.firstLimit,trivial⟩
  have bad (l : Limit i) : False := l.1.elim fun j k => m j trivial k
  have v : Cap d x.node p i Y :=
    ⟨x.laws,b,fun _ k _ _ w => (h _ k _ _ w).elim,
      fun _ k _ _ w => (h _ k _ _ w).elim,fun _ _ j l => (m j trivial l).elim,
      fun l => (bad l).elim,fun l => (bad l).elim⟩
  obtain ⟨y,w,u⟩ := cap v
  refine ⟨y,w,_,Y,u,?_⟩
  intro t k n W z
  have a := (u.bound _ k _ _ z).eq_or_lt.resolve_right (m n trivial)
  subst n
  rwa [y.laws.one z (y.laws.down k u.atIndex)]

end Strand
end NamedGame

end
end PaperII.HighPath
