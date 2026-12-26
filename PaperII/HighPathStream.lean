import PaperII.HighPathView

/-!
# Filtration data with a different Boolean word at each node

The static scan, order type, and rank calculations are the same as
in the line and series arguments. The word may depend on the node
and be a genuinely new real in the extension.
-/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Display
open NamedGame
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {K : Game.Cuts a b c} {C : Iteration.Table P}

structure Stream (P X : Type) [Preorder P] where
  pick : I → P → X → Prop
  ht : X → I
  lower : ∀ {p q x i}, q ≤ p → pick i p x → pick i q x
  same : ∀ {p x y i}, pick i p x → pick i p y → x = y
  total : ∀ i p, ∃ q ≤ p, ∃ x, pick i q x
  inc : ∀ {i j p x y}, pick i p x → pick j p y → i < j → ht x < ht y

structure Screen (P X : Type) [Preorder P] (K : Game.Cuts a b c) (C : Iteration.Table P) where
  stream : Stream P X
  node : X → Set c.ToType
  chart : X → Check.Chart c
  word : X → ℕ → Value P
  key : PsiBool.Word P
  enum : X → ℕ → Level
  good : ∀ x, Check.Correct a b (node x) (chart x)
  height : ∀ x, (chart x).mu = stream.ht x
  valid : ∀ {δ p y}, Moore.Reading.Limit δ → stream.pick δ p y →
    NamedGame.Sample.Valid K (node y)
  mono : ∀ {i j p x y}, stream.pick i p x → stream.pick j p y → i < j → node x ⊆ node y
  cover : ∀ p z, ∃ q ≤ p, ∃ i x, stream.pick i q x ∧ z ∈ node x
  cont : ∀ {δ p y}, Moore.Reading.Limit δ → stream.pick δ p y →
    ∀ z ∈ node y, ∃ q ≤ p, ∃ i < δ, ∃ x, stream.pick i q x ∧ z ∈ node x
  tail : ∀ {δ p y}, Moore.Reading.Limit δ → stream.pick δ p y →
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, stream.pick i r x →
      ∃ v ≤ r, NamedGame.Sample.Ticket C K (node x) (node y) v (word y)

open NamedGame NamedGame.Strand Neutral.Compact
abbrev Node (c : O) := {X : Set c.ToType // Shape X}
variable {T : Menu.Book P} (U : Chain (Menu.demand K T))

def flow : Stream P (Node c) where
  pick i p x := U.Has i p x.val
  ht x := Check.index (otp x.val ω₁)
  lower l e := U.laws.down l e
  same e f := Subtype.ext (U.laws.one e f)
  total i p := by
    obtain ⟨q,k,X,h⟩ := (U.node i).total p
    exact ⟨q,k,⟨X,U.laws.shape h⟩,h⟩
  inc := by
    intro i j p x y e f l
    apply (lv_ord ..).mp
    change (Check.index (otp x.val ω₁)).toOrd.val < (Check.index (otp y.val ω₁)).toOrd.val
    rw [Check.index_val x.property.initial.1,Check.index_val y.property.initial.1]
    exact (U.laws.strict e f l).height

def display (h : Iteration.Ladder C) (g : U.Serves C) (key : PsiBool.Word P) (enum : I → ℕ → I) :
    Screen P (Node c) K C where
  stream := flow U
  node x := x.val
  chart x := Check.chart a b x.val
  word x := Sample.letters T ((flow U).ht x)
  key := key
  enum x := enum ((flow U).ht x)
  good x := Check.chart_ok a b x.property.small x.property.initial
  height x := lv_inj (((Check.chart_ok a b x.property.small x.property.initial).mu.length).symm.trans
    (Check.index_val x.property.initial.1).symm)
  valid l y := U.valid l y
  mono x y e := (U.laws.strict x y e).sub
  cover p z := by
    obtain ⟨q,k,i,X,x,r⟩ := U.covers p z
    exact ⟨q,k,i,⟨X,U.laws.shape x⟩,x,r⟩
  cont := by
    intro δ p y l m z b
    obtain ⟨q,k,i,o,X,x,r⟩ := U.laws.cont m l z b
    exact ⟨q,k,i,o,⟨X,U.laws.shape x⟩,x,r⟩
  tail := by
    intro δ p y l m
    obtain ⟨q,k,t,o,f⟩ := U.ticket g h l m
    exact ⟨q,k,t,o,fun r g i a b x h => f r g i a b x.val h⟩

end Display

end
end PaperII.HighPath
