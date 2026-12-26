import Neutral.Direct
/-! One real encodes the whole graph. A vertex computes a countable NOR
of its children, its positive input tests, and an optional true constant.
An independent countable graph presents ordinal labels by predecessor sets.
No choice of ranking, truth assignment, or ordinal collapse affects output. -/
namespace Neutral
open Moore Moore.Reading Ordinal Set
noncomputable section
abbrev History (δ : I) := ↥(Iio δ) → Word
abbrev Stream := I → Word
def past (X : Stream) (δ : I) : History δ := fun i => X i.val

namespace Code

def bit (r : Word) (tag i j : ℕ) : Prop := r (Nat.pair tag (Nat.pair i j)) = true
def Collapse (r : Word) (v : ℕ → I) : Prop :=
  ∀ i (ξ : I), ξ < v i ↔ ∃ j, bit r 0 i j ∧ v j = ξ

theorem collapse_unique {r : Word} {v w : ℕ → I} (a : Collapse r v) (b : Collapse r w) :
    v = w := by
  have same (ξ : I) : ∀ i, v i = ξ → v i = w i := by
    induction ξ using WellFounded.induction (wellFounded_lt (α := I)) with
    | h ξ ih =>
      intro i e
      have eq (j) (hj : bit r 0 i j) : v j = w j := by
        apply ih (v j) _ j rfl
        rw [← e]
        exact (a i _).mpr ⟨j,hj,rfl⟩
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        obtain ⟨j,hj,ej⟩ := (a i _).mp h
        exact lt_irrefl _ ((b i _).mpr ⟨j,hj,(eq j hj).symm.trans ej⟩)
      · apply le_of_not_gt
        intro h
        obtain ⟨j,hj,ej⟩ := (b i _).mp h
        exact lt_irrefl _ ((a i _).mpr ⟨j,hj,(eq j hj).trans ej⟩)
  exact funext (fun i => same _ i rfl)

def xTest (r : Word) (i j k : ℕ) := bit r 3 i (Nat.pair j k)
def cTest (r : Word) (i j k l : ℕ) := bit r 4 i (Nat.pair j (Nat.pair k l))

def Valid (r : Word) (δ : I) (v ρ : ℕ → I) : Prop :=
  Collapse r v ∧
  (∀ i j, bit r 2 i j → ρ j < ρ i) ∧
  (∀ i j k, xTest r i j k → v j < δ) ∧
  (∀ i j k l, cTest r i j k l → Order.IsSuccLimit (v j).toOrd.val)

def Leaf {δ : I} (C : LadderTable) (X : History δ) (r : Word) (v : ℕ → I) (i : ℕ) : Prop :=
  bit r 1 i 0 ∨ (∃ j k, xTest r i j k ∧ ∃ h : v j < δ, X ⟨v j,h⟩ k = true) ∨
    ∃ j k l, cTest r i j k l ∧ C (v j).toOrd.val k = (v l).toOrd.val

def Truth {δ : I} (C : LadderTable) (X : History δ) (r : Word) (v : ℕ → I)
    (t : Word) : Prop :=
  ∀ i, t i = true ↔ ¬ Leaf C X r v i ∧ ¬ ∃ j, bit r 2 i j ∧ t j = true

def Eval {δ : I} (C : LadderTable) (X : History δ) (r y : Word) : Prop :=
  ∃ v ρ t, Valid r δ v ρ ∧ Truth C X r v t ∧ ∀ k, y k = t (2*k)

theorem unique {δ : I} {C : LadderTable} {X : History δ} {r y z : Word}
    (a : Eval C X r y) (b : Eval C X r z) : y = z := by
  obtain ⟨v,ρ,t,h,ht,ey⟩ := a
  obtain ⟨w,_,u,g,hu,ez⟩ := b
  have e := collapse_unique h.1 g.1
  subst w
  have eq (ξ : I) : ∀ i, ρ i = ξ → t i = u i := by
    induction ξ using WellFounded.induction (wellFounded_lt (α := I)) with
    | h ξ ih =>
      intro i ei
      have sub (j) (hj : bit r 2 i j) : t j = u j :=
        ih (ρ j) (ei ▸ h.2.1 i j hj) j rfl
      apply Bool.eq_iff_iff.mpr
      rw [ht,hu]
      apply and_congr_right
      intro _
      apply not_congr
      exact exists_congr fun j => and_congr_right fun hj => by rw [sub j hj]
  exact funext fun k => (ey k).trans ((eq _ _ rfl).trans (ez k).symm)

/-- Only the negative constant flag is needed for constant sequences. -/
def constCode (y : Word) : Word := fun n =>
  if n.unpair.1 = 1 then !(y (n.unpair.2.unpair.1 / 2)) else false

theorem constant {δ : I} (C : LadderTable) (X : History δ) (y : Word) :
    Eval C X (constCode y) y := by
  let zero : I := Ordinal.ToType.mk ⟨0,Ordinal.omega_pos _⟩
  have bot (ξ : I) : ¬ ξ < zero := by
    intro h
    have a := Ordinal.ToType.mk.symm.strictMono h
    simp only [zero,OrderIso.symm_apply_apply] at a
    exact (not_lt_of_ge zero_le) (show ξ.toOrd.val < 0 from a)
  refine ⟨fun _ => zero,fun _ => zero,fun n => y (n / 2),?_,?_,?_⟩
  · simp [Valid,Collapse,xTest,cTest,bit,constCode,bot]
  · intro i
    simp [Leaf,bit,xTest,cTest,constCode]
  · intro k
    simp
end Code
end
end Neutral
