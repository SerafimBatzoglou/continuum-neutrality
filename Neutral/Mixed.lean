import Neutral.Code
import Moore.Second

/-! The mixed case and the four cases of the joint implication. -/
namespace Neutral
open Moore Moore.Reading Ordinal Cardinal Set
noncomputable section

/-- A finite binary word has exactly the positions below its length. -/
abbrev Piece := Σ n : ℕ, Fin n → Bool
abbrev Writer := I → Piece
def Agrees (p : Piece) (z : Word) : Prop := ∀ i : Fin p.1, p.2 i = z i.val
def Writes (w : ℕ → Piece) (z : Word) : Prop :=
  (∃ m, ∀ n ≥ m, Agrees (w n) z) ∧ ∀ k, ∃ m, ∀ n ≥ m, k < (w n).1

theorem writes_unique {w : ℕ → Piece} {z z' : Word}
    (a : Writes w z) (b : Writes w z') : z = z' := by
  obtain ⟨i,hi⟩ := a.1
  obtain ⟨j,hj⟩ := b.1
  funext k
  obtain ⟨l,hl⟩ := a.2 k
  let m := max (max i j) l
  have t : k < (w m).1 := hl _ (le_max_right _ _)
  exact (hi m ((le_max_left _ _).trans (le_max_left _ _)) ⟨k,t⟩).symm.trans
    (hj m ((le_max_right _ _).trans (le_max_left _ _)) ⟨k,t⟩)

def column (z : Word) (j : ℕ) : Word := fun k => z (Nat.pair j k)
def AtLimit (δ : I) : Prop := Order.IsSuccLimit δ.toOrd.val

def Prediction (C : LadderTable) (X : Stream) (f : Writer) (z : Stream) : Prop :=
  ∀ δ, AtLimit δ →
    (∃ L : ℕ → I, (∀ n, (L n).toOrd.val = C δ.toOrd.val n) ∧ Writes (f ∘ L) (z δ)) ∧
      ∃ j, X δ = column (z δ) j

def U : Prop := ∀ C, GoodLadder C → ∀ X, ∃ f z, Prediction C X f z

def Output {δ : I} (C : LadderTable) (X : History δ) (i : Address) (y : Word) : Prop :=
  ∃ r, Direct C i r ∧ Code.Eval C X r y

def D : Prop :=
  ∀ C, GoodLadder C → ∀ X f z, Prediction C X f z →
    ∃ δ, AtLimit δ ∧ ∃ i, Output C (past X δ) i (X δ)

theorem output_unique {δ : I} {C : LadderTable} {X : History δ} {i : Address} {y z : Word}
    (a : Output C X i y) (b : Output C X i z) : y = z := by
  obtain ⟨r,hr,hy⟩ := a
  obtain ⟨s,hs,hz⟩ := b
  have e := direct_unique hr hs
  subst s
  exact Code.unique hy hz

theorem avoid (big : ℵ_ (2 : Ordinal.{0}) < 𝔠) (C : LadderTable) (δ : I) (X : History δ) :
    ∃ y : Word, ∀ i, ¬ Output C X i y := by
  by_contra! h
  choose i hi using h
  have inj : Function.Injective i := by
    intro y z e
    exact output_unique (e ▸ hi y : Output C X (i z) y) (hi z)
  have bound := mk_le_of_injective inj
  rw [word_card,address_card] at bound
  exact big.not_ge bound

theorem diagonal (big : ℵ_ (2 : Ordinal.{0}) < 𝔠) (C : LadderTable) :
    ∃ X : Stream, ∀ δ i, ¬ Output C (past X δ) i (X δ) := by
  choose step spec using avoid big C
  let F (δ : I) (x : ∀ i : I, i < δ → Word) := step δ (fun j => x j.val j.property)
  let X : Stream := wellFounded_lt.fix (C := fun _ : I => Word) F
  refine ⟨X,fun δ i => ?_⟩
  have e : X δ = step δ (past X δ) := WellFounded.fix_eq wellFounded_lt F δ
  rw [e]
  exact spec δ _ i

theorem mixed_upper (d : D) (u : U) : 𝔠 ≤ ℵ_ (2 : Ordinal.{0}) := by
  by_contra! big
  obtain ⟨C,hC⟩ := Moore.ladder_exists
  obtain ⟨X,hX⟩ := diagonal big C
  obtain ⟨f,z,h⟩ := u C hC X
  obtain ⟨δ,_,i,out⟩ := d C hC X f z h
  exact hX δ i out

theorem omega_limit : ∃ δ, AtLimit δ := by
  refine ⟨Ordinal.ToType.mk ⟨ω,Ordinal.omega0_lt_omega_one⟩,?_⟩
  unfold AtLimit Ordinal.ToType.toOrd
  rw [OrderIso.symm_apply_apply]
  exact Ordinal.isSuccLimit_omega0

def ReadsAll : Prop := ∀ C, GoodLadder C → ∀ r, ∃ i, Direct C i r

theorem ReadsAll.dep (h : ReadsAll) : D := by
  intro C hC X f z _
  obtain ⟨δ,hδ⟩ := omega_limit
  obtain ⟨i,hi⟩ := h C hC (Code.constCode (X δ))
  exact ⟨δ,hδ,i,_,hi,Code.constant _ _ _⟩

def P (T : TestFamily) : Prop := A T ∨ Phi ∧ D
def Q (B : Prop) : Prop := (B ∧ U) ∨ (FixedPsi ∧ Cardinal.continuum.{0} ≠ ℵ₁)

theorem lower (n : Cardinal.continuum.{0} ≠ ℵ₁) : ℵ_ (2 : Ordinal.{0}) ≤ 𝔠 := by
  have b := Order.succ_le_of_lt (lt_of_le_of_ne aleph_one_le_continuum n.symm)
  rwa [Cardinal.succ_aleph, one_add_one_eq_two] at b

theorem A.upper_real {T : TestFamily} (a : A T) : 𝔠 ≤ ℵ_ (2 : Ordinal.{0}) :=
  le_trans (Cardinal.power_le_power_left two_ne_zero (aleph0_le_aleph 1)) a.upper

/-- ALM Proposition 2.3 is an explicit external hypothesis.
No additional axiom is introduced. -/
theorem exact_pair {T : TestFamily} {B : Prop}
    (alm : A T → B → Cardinal.continuum.{0} = 2 ^ ℵ₁)
    (p : P T) (q : Q B) : Cardinal.continuum.{0} = ℵ_ 2 := by
  rcases p with a|⟨h,d⟩ <;> rcases q with ⟨b,u⟩|⟨s,n⟩
  · exact (alm a b).trans a.eq
  · exact le_antisymm a.upper_real (lower n)
  · exact le_antisymm (mixed_upper d u) h.lower
  · exact Moore.exact_fixed h s

theorem joint (T : TestFamily) (B : Prop) (p : Phi) (q : FixedPsi) (h : ReadsAll) :
    P T ∧ Q B := ⟨.inr ⟨p,h.dep⟩,.inr ⟨q,p.not_CH⟩⟩

end
end Neutral
