import PaperII.HighPathAuction

/-!
# The total named array of trials
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {L D E : Sheet} {B : Family P Sheet}

abbrev ArrayOf (P : Type) [Preorder P] := Node → ℕ → Mix.Name P ℕ

def noted (a : ArrayOf P) (p : P) (v : Chip) := ((a v.1 v.2.1).val v.2.2).atCond p

def Safe (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) :=
  ∀ p D, (∀ v ∈ D, noted a p v) → Sound t T W p D

def promise (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) :=
  Entries T W ∧ ∃ a, Safe t T W a

variable (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))

abbrev action := Named.block (trial t T W)

def paid (a : Duo P Sheet) (v : Chip) :=
  let _ := (action t T W).order
  ∃ D, Sound t T W a.1 D ∧ v ∈ D ∧ a ≤ (a.1,Mix.Name.pure D)

theorem paid_down {a b : Duo P Sheet} {v : Chip}
    (l : (action t T W).order.le b a) (e : paid t T W a v) : paid t T W b v := by
  let _ := (action t T W).order
  obtain ⟨D,k,i,h⟩ := e
  exact ⟨D,k.down l.1,i,(action t T W).restrict (le_trans l h)⟩

theorem paid_sound (a : Duo P Sheet) (D : Sheet) (h : ∀ v ∈ D, paid t T W a v) :
    Sound t T W a.1 D := by
  apply Sound.regular
  intro p l
  obtain ⟨q,r,F,b⟩ := a.2.total p
  have m (v : Chip) (i : v ∈ D) : v ∈ F ∧ Sound t T W q F := by
    obtain ⟨E,u,k,c⟩ := h v i
    obtain ⟨f,z⟩ := c.2 q (r.trans l) F E b rfl q le_rfl (u.down (r.trans l)) ⟨_,k⟩
    exact ⟨f k,z⟩
  refine ⟨q,r,?_⟩
  by_cases e : D.Nonempty
  · obtain ⟨v,i⟩ := e
    exact (m v i).2.sub (fun u j => (m u j).1)
  rw [Finset.not_nonempty_iff_eq_empty.mp e]
  exact empty t T W q

theorem paid_dense (a : Duo P Sheet) (x : Node) (n : ℕ) :
    let _ := (action t T W).order
    ∃ b ≤ a, ∃ k, paid t T W b (x,n,k) := by
  let _ := (action t T W).order
  intro _
  obtain ⟨q,k,E,e⟩ := a.2.total a.1
  have ok : ∃ r ≤ q, ∃ F, Sound t T W r F ∧ ((trial t T W).le F E).atCond r := by
    by_cases h : ∃ r ≤ q, Sound t T W r E
    · obtain ⟨r,d,s⟩ := h
      exact ⟨r,d,E,s,(trial t T W).refl E r⟩
    exact ⟨q,le_rfl,∅,empty ..,fun r d s _ => (h ⟨r,d,s⟩).elim⟩
  obtain ⟨r,d,F,s,z⟩ := ok
  obtain ⟨D,m,h,j,b⟩ := extend s x n
  exact ⟨(r,Mix.Name.pure D),
    Forest.pure (d.trans k) (Value.down _ d e) ((trial t T W).trans _ _ _ _ (subset h j) z),
    m,D,h,b,le_rfl⟩

def bids :
    let _ := (action t T W).order
    ArrayOf (Duo P Sheet) := by
  let _ := (action t T W).order
  intro _ x n
  refine ⟨fun k => Value.close fun a => paid t T W a (x,n,k),?_,?_⟩
  · intro a i j u v
    obtain ⟨b,k,l⟩ := u a le_rfl
    obtain ⟨c,f,g⟩ := v b k
    let D : Sheet := {(x,n,i),(x,n,j)}
    have s : Sound t T W c.1 D := paid_sound t T W c D (by
      intro y h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact paid_down t T W f l
      obtain rfl := Finset.mem_singleton.mp h
      exact g)
    exact s.1 (x,n,i) (by simp [D]) (x,n,j) (by simp [D]) rfl rfl
  intro a
  obtain ⟨b,k,m,h⟩ := paid_dense t T W a x n
  exact ⟨b,k,m,fun c l => ⟨c,le_rfl,paid_down t T W l h⟩⟩

theorem bids_valid (a : Duo P Sheet) (D : Sheet)
    (h : let _ := (action t T W).order
         ∀ v ∈ D, noted (bids t T W) a v) : Sound t T W a.1 D := by
  let _ := (action t T W).order
  have w (F : Sheet) (g : F ⊆ D) (b : Duo P Sheet) (l : b ≤ a) :
      ∃ c ≤ b, ∀ v ∈ F, paid t T W c v := by
    induction F using Finset.induction_on with
    | empty => exact ⟨b,le_rfl,by simp⟩
    | @insert v F _ ih =>
      obtain ⟨c,k,m⟩ := ih (fun _ i => g (Finset.mem_insert_of_mem i))
      obtain ⟨d,j,e⟩ := h v (g (Finset.mem_insert_self ..)) c (k.trans l)
      refine ⟨d,j.trans k,?_⟩
      intro y r
      rcases Finset.mem_insert.mp r with rfl|i
      · exact e
      exact paid_down t T W j (m _ i)
  apply Sound.regular
  intro q k
  obtain ⟨c,m,g⟩ := w D (Finset.Subset.refl _) _ ((action t T W).same k a.2)
  exact ⟨_,m.1,paid_sound t T W c D g⟩

end Rain

end
end PaperII.HighPath
