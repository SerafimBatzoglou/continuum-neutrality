import PaperII.HighPathSingle
import PaperII.HighPathCompact

/-!
# Coding Boolean envelopes in the small pages

Only the cardinality of the page language is used. Graphs that are
not names give defaults where needed. Along any projection on which
the graph is the pullback of an actual name, its decoding is exact.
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

open Neutral.Long
namespace BitMenu
open Menu (Column)
open Neutral.Jobs (DeckBits)
variable {R X : Type} [Preorder R]

def fixed (v : X → Value P) (x : X) (p : P) :=
  (v x).atCond p ∧ ∀ q ≤ p, ∀ y, (v y).atCond q → x = y

def choice (x₀ : X) (v : X → Value P) : Mix.Name P X := by
  let W (x) (p) := fixed v x p ∨ (x = x₀ ∧ ∀ q ≤ p, ∀ y, ¬ fixed v y q)
  have down (x) (p q) (g : q ≤ p) (h : W x p) : W x q := by
    rcases h with ⟨f,r⟩ | ⟨e,t⟩
    · exact .inl ⟨Value.down _ g f,fun _ k => r _ (k.trans g)⟩
    exact .inr ⟨e,fun _ k => t _ (k.trans g)⟩
  have one (p x y) (a : W x p) (b : W y p) : x = y := by
    rcases a with a|a <;> rcases b with b|b
    · exact a.2 _ le_rfl _ b.1
    · exact (b.2 p le_rfl _ a).elim
    · exact (a.2 p le_rfl _ b).elim
    exact a.1.trans b.1.symm
  refine ⟨fun x => Value.close (W x),?_,?_⟩
  · intro p x y a b
    obtain ⟨q,g,h⟩ := a _ le_rfl
    obtain ⟨r,k,e⟩ := b q g
    exact one _ _ _ (down _ _ _ k h) e
  intro p
  by_cases h : ∃ q ≤ p, ∃ y, fixed v y q
  · obtain ⟨q,l,y,b⟩ := h
    exact ⟨q,l,y,fun r e => ⟨r,le_rfl,down _ _ _ e (.inl b)⟩⟩
  push Not at h
  exact ⟨p,le_rfl,x₀,fun r e => ⟨r,le_rfl,down _ _ _ e (.inr ⟨rfl,h⟩)⟩⟩

theorem tracks (π : Projection R P) (x₀ : X) (v : X → Value P)
    (b : Mix.Name R X) (e : ∀ x r, (b.val x).atCond r ↔ (v x).atCond (π.proj r))
    (x r) : (b.val x).atCond r ↔ ((choice x₀ v).val x).atCond (π.proj r) := by
  have one (x r) (h : (b.val x).atCond r) :
      ((choice x₀ v).val x).atCond (π.proj r) := by
    intro p l
    refine ⟨p,le_rfl,.inl ⟨Value.down _ l ((e _ _).mp h),?_⟩⟩
    intro q k y u
    obtain ⟨s,g,a⟩ := π.lift r q (k.trans l)
    exact b.single s x y (Value.down _ g h) ((e y s).mpr (Value.down _ a u))
  refine ⟨one x r,?_⟩
  intro a
  apply Value.regular
  intro t g
  obtain ⟨s,k,y,o⟩ := b.total t
  cases (choice x₀ v).single _ _ _ (Value.down _ (π.mono (k.trans g)) a) (one y s o)
  exact ⟨s,k,o⟩

abbrev Slots := (I × ℕ × ℕ × Column) ⊕ (I × ℕ × Bool)

open Continuum.Iteration.ListName (prod)

theorem fits : #Slots ≤ #DeckBits := by
  have s := aleph0_lt_aleph_one.{0}.le
  have j : #I = ℵ₁ := Branches.level_card
  have m := j.le
  have i : Infinite I := aleph0_le_mk_iff.mp (s.trans_eq j.symm)
  have n := mk_nat.le.trans s
  have f := (mk_finset_of_infinite I).le.trans m
  have l : #Slots ≤ ℵ₁ := by
    rw [Slots,mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact add_le_of_le s
      (prod s m (prod s n (prod s n (prod s f n))))
      (prod s m (prod s n (mk_le_aleph0.trans s)))
  exact (l.trans j.ge).trans (mk_le_of_injective
    (f := fun i : I => (Sum.inr (.inr (i,0)) : DeckBits))
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1)

def slot : Slots ↪ DeckBits := Classical.choice ((le_def ..).mp fits)

def digits (T : Menu.Book P) : Slots → Value P
  | .inl (i,m,k,v) => (T.col i m k).val v
  | .inr (i,k,w) => (T.bit i k).val w

def encode (T : Menu.Book P) : DeckBits → Value P :=
  Function.extend slot (digits T) (fun _ => ⊥)

theorem digit (T : Menu.Book P) (i : Slots) : encode T (slot i) = digits T i :=
  slot.injective.extend_apply _ _ _

def decode (v : DeckBits → Value P) : Menu.Book P where
  col i m k := choice (∅,0) fun x => v (slot (.inl (i,m,k,x)))
  bit i k := choice false fun x => v (slot (.inr (i,k,x)))

structure Agrees (π : Projection R P) (T : Menu.Book R) (S : Menu.Book P) : Prop where
  col : ∀ i m k x r, ((T.col i m k).val x).atCond r ↔ ((S.col i m k).val x).atCond (π.proj r)
  bit : ∀ i k x r, ((T.bit i k).val x).atCond r ↔ ((S.bit i k).val x).atCond (π.proj r)

theorem agree (π : Projection R P) (T : Menu.Book R) (v : DeckBits → Value P)
    (e : ∀ i r, (encode T i).atCond r ↔ (v i).atCond (π.proj r)) :
    Agrees π T (decode v) := by
  constructor
  · intro i m k
    apply tracks π (∅,0) (fun x => v (slot (.inl (i,m,k,x))))
    intro x r
    simpa only [digit,digits] using e (slot (.inl (i,m,k,x))) r
  intro i k
  apply tracks π false (fun x => v (slot (.inr (i,k,x))))
  intro x r
  simpa only [digit,digits] using e (slot (.inr (i,k,x))) r

theorem Agrees.trial {π : Projection R P} {T : Menu.Book R} {S : Menu.Book P}
    (h : Agrees π T S) (K : Cuts a b c) (Y : Set c.ToType) (n) (X) (r : R)
    (e : ((Menu.demand K S).test Y n X).atCond (π.proj r)) :
    ((Menu.demand K T).test Y n X).atCond r := by
  intro t k
  obtain ⟨q,u,l⟩ := e _ (π.mono k)
  obtain ⟨s,g,d⟩ := π.lift t q u
  obtain ⟨j,w⟩ := Menu.monotone _ d le_rfl l
  refine ⟨s,g,j,?_⟩
  intro f z w' y
  apply w f _ w' (fun k a x e => y k a x ((h.bit _ _ _ _).mpr e))
  intro η a
  obtain ⟨v,m,b,t⟩ := z η a
  exact ⟨v,m,b,fun k a x e => t _ a x ((h.col _ _ _ _ _).mpr e)⟩

end BitMenu

end NamedGame

end
end PaperII.HighPath
