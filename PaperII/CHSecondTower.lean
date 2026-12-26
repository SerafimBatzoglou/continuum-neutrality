import PaperII.CHSecondRequest
import Neutral.Widths

/-! # Filtration heights in a tower of prefix models -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

namespace Request
variable (R : Request P) {A : Address} {ρ : I}

def hit (A : Address) (x : A.c.ToType) := {p | (¬R.on p A ∧ ∀ q ≤ p, ¬R.on q A) ∨
  ∃ i : I, (member R.data i x).atCond p}

def list (A : Address) (i : I) := {p | (¬R.on p A ∧ ∀ q ≤ p, ¬R.on q A) ∨
  ∃ S : Set A.c.ToType, S.Countable ∧ Fixed R.data p i S}

theorem hit_dense (A : Address) (x : A.c.ToType) : Prefix.Dense (R.hit A x) := by
  intro p
  by_cases m : ∃ q ≤ p, R.on q A
  · obtain ⟨q,l,h⟩ := m
    obtain ⟨r,k,i,b⟩ := cover (R.rows h) x
    exact ⟨r,k.trans l,.inr ⟨i,b⟩⟩
  push Not at m
  exact ⟨p,le_rfl,.inl ⟨m p le_rfl,m⟩⟩

theorem list_dense (tot : Total P) (A : Address) (i : I) : Prefix.Dense (R.list A i) := by
  intro p
  by_cases m : ∃ q ≤ p, R.on q A
  · obtain ⟨q,l,h⟩ := m
    obtain ⟨r,k,b⟩ := node tot (R.rows h) i
    exact ⟨r,k.trans l,.inr b⟩
  push Not at m
  exact ⟨p,le_rfl,.inl ⟨m p le_rfl,m⟩⟩

/-- The portion of elementarity needed to identify the node at one
model height. All requirements concern only internal prefix conditions. -/
structure Slice (R : Request P) (A : Address) (M : Set P) (ρ : I) (S : Set A.c.ToType) :
    Prop where
  lim : AtLimit ρ
  count : S.Countable
  above : ∀ x ∈ S, ∀ p ∈ M, (∃ i, (member R.data i x).atCond p) →
    ∃ i < ρ, (member R.data i x).atCond p
  inside : ∀ i < ρ, ∀ p ∈ M, ∀ Y : Set A.c.ToType, Y.Countable → Fixed R.data p i Y → Y ⊆ S

def Matches (A : Address) (M : Set P) (ρ : I) (S : Set A.c.ToType) (r : P) : Prop :=
  (∀ x ∈ S, Master r M (R.hit A x)) ∧ (∀ i < ρ, Master r M (R.list A i))

variable {R} {M : Set P} {S : Set A.c.ToType}

theorem fixed_at (g : R.on p A) (s : R.Slice A M ρ S) (m : R.Matches A M ρ S p) :
    Fixed R.data p ρ S := by
  intro x q l
  constructor
  · intro h
    obtain ⟨u,d,i,low,b⟩ := continuous (R.rows (R.down l g)) s.lim h
    obtain ⟨v,k,t,z,zu,zv⟩ := m.2 i low u (d.trans l)
    obtain ⟨Y,small,e⟩ := t.resolve_left (fun a =>
      a.2 z zv (R.down (zu.trans (d.trans l)) g))
    exact s.inside i low _ k _ small e ((e x z zv).mp (Value.down _ zu b))
  intro w
  apply Value.regular
  intro u d
  obtain ⟨v,k,t,z,zu,zv⟩ := m.1 _ w u (d.trans l)
  obtain ⟨i,lo,e⟩ := s.above _ w _ k (t.resolve_left (fun a =>
    a.2 z zv (R.down (zu.trans (d.trans l)) g)))
  exact ⟨z,zu,mono (R.rows (R.down (zu.trans (d.trans l)) g)) lo.le (Value.down _ zv e)⟩

theorem fixed_union (g : R.on p A) {ν : I} (L : Ladder ν) (lim : AtLimit ν)
    {Y : ℕ → Set A.c.ToType} (w : ∀ n, Fixed R.data p (L.seq n) (Y n)) :
    Fixed R.data p ν (⋃ n, Y n) := by
  intro x q k
  constructor
  · intro h
    obtain ⟨u,d,i,low,b⟩ := continuous (R.rows (R.down k g)) lim h
    obtain ⟨n,e⟩ := L.high i low
    exact mem_iUnion.mpr ⟨n,(w n _ u (d.trans k)).mp
      (mono (R.rows (R.down (d.trans k) g)) e.le b)⟩
  intro h
  obtain ⟨n,e⟩ := mem_iUnion.mp h
  exact mono (R.rows (R.down k g)) (L.low n).le ((w n x q k).mpr e)

theorem tall {j : ℕ → I} (inc : StrictMono j) :
    ∃ ν : I, AtLimit ν ∧ (∀ n, j n < ν) ∧ ∀ i < ν, ∃ n, i < j n := by
  have h : {i : I | ∀ n, j n < i}.Nonempty := by
    obtain ⟨ν,e⟩ := Reading.bound (countable_range j)
    exact ⟨ν,fun n => e _ (mem_range_self _)⟩
  obtain ⟨ν,l,min⟩ := wellFounded_lt.has_min _ h
  have k (i) (w : i < ν) : ∃ n, i < j n := by
    by_contra! bad
    exact min i (fun n => (inc (Nat.lt_succ_self _)).trans_le (bad (n+1))) w
  refine ⟨ν,Check.limit_iff.mp ⟨⟨_,l 0⟩,?_⟩,l,k⟩
  intro i w
  obtain ⟨n,e⟩ := k i w
  exact ⟨j n,e,l n⟩

end Request

end Filter

end
end PaperII.CHSecond
