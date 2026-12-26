import Neutral.TwoStep
/-! A coordinate name for a countable sequence of finite words is
decided on a dense set below its base by total properness. After the
length is fixed only countably many coordinates are involved. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open Continuum.Value (some_at all_at)
noncomputable section
variable {P : Type} [Preorder P] {p : P} {N : Input P}

structure SequenceName (P : Type) [Preorder P] where
  height : I → Value P
  letter : I → Piece → Value P

namespace SequenceName
variable (A : SequenceName P)

def names (t : Part) :=
  A.height t.top ⊓ ⨅ i : Iio t.top, A.letter i.val (t.value i)

structure Legal (N : Input P) (p : P) : Prop where
  total : (⨆ i, A.height i).atCond p
  single : ∀ q ≤ p, ∀ i j, (A.height i).atCond q → (A.height j).atCond q → i = j
  defined : ∀ q ≤ p, ∀ i, (A.height i).atCond q →
    ∀ j < i, (⨆ x, A.letter j x).atCond q
  unique : ∀ q ≤ p, ∀ j x y, (A.letter j x).atCond q → (A.letter j y).atCond q → x = y
  test : ∀ q ≤ p, ∀ i, (A.height i).atCond q → ∀ δ ≤ i, AtLimit δ → ∀ y : Row δ,
    N.fixes q y → ∀ w : Writer, (∀ n, (A.letter (y.1.seq n) (w (y.1.seq n))).atCond q) →
      Success y.1 w y.2

variable {A} (a : A.Legal N p)
include a

theorem decided (tot : Total P) : (⨆ t, A.names t).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,k,i,m⟩ := (some_at ..).mp a.total q l
  have : Countable (Iio i) := (Branches.initial_countable _).to_subtype
  let D := fun j : Iio i => {s | ¬ Compatible s r ∨ ∃ w, (A.letter j.val w).atCond s}
  have d (j) : Dense (D j) := by
    intro t
    by_cases e : Compatible t r
    · obtain ⟨u,g,f⟩ := e
      obtain ⟨s,v,w,h⟩ := (some_at ..).mp
        (a.defined r (k.trans l) i m j.val j.property) _ f
      exact ⟨s,v.trans g,.inr ⟨w,h⟩⟩
    exact ⟨t,le_rfl,.inl e⟩
  obtain ⟨s,v,h⟩ := together tot D d r
  have pick (j : Iio i) : ∃ w, (A.letter j.val w).atCond s := by
    obtain ⟨u,b,e⟩ := h j
    obtain ⟨w,t⟩ := b.resolve_left (fun z => z ⟨s,e,v⟩)
    exact ⟨w,Value.down _ e t⟩
  choose w u using pick
  exact ⟨s,v.trans k,⟨i,w⟩,Value.down _ v m,(all_at ..).mpr u⟩

theorem same (q : P) (l : q ≤ p) (s t : Part)
    (u : (A.names s).atCond q) (w : (A.names t).atCond q) : s = t := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  obtain rfl := a.single q l i j u.1 w.1
  have eq : x = y := funext fun k => a.unique q l k.val _ _
    ((all_at ..).mp u.2 k) ((all_at ..).mp w.2 k)
  exact eq ▸ rfl

theorem allowed (q : P) (l : q ≤ p) (s : Part) (u : (A.names s).atCond q) : Allows N q s := by
  intro δ k h r v y e
  apply a.test _ (v.trans l) s.top (Value.down _ v u.1) _ k h _ e
  intro n
  have m := (y.1.low n).trans_le k
  rw [Part.words,dite_eq_left m]
  exact Value.down _ v ((all_at ..).mp u.2 ⟨_,m⟩)

def full (a : A.Legal N p) (tot : Total P) : Full N :=
  ⟨p,A.names,decided a tot,same a,allowed a⟩

end SequenceName
end
end Neutral.ListStep.Prefix
