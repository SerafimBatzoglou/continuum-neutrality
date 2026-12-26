import Neutral.PanelCode
import Neutral.WeakPair
/-! The small requests. Decoding uses a default for a malformed
finite-index graph, so there is no preliminary validity test on
the scheduled Boolean bit names. -/
namespace Neutral.Jobs
open Moore Moore.Reading Moore.PhiTree Moore.Branches Cardinal Set Compact
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod)
open scoped Classical
noncomputable section

inductive Kind | compact | zero | wide
  deriving DecidableEq

instance : Finite Kind :=
  Finite.of_surjective (fun i : Fin 3 => ![Kind.compact,.zero,.wide] i)
    (by rintro (_|_|_); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩)

abbrev RowBits := Ticket × I × ℕ
abbrev DeckBits := RowBits ⊕ (RowBits × I) ⊕ (I × ℕ)
abbrev TreeBits (J : Type) := Field × ℕ × Random.Cut J

def Cells : Kind → Type
  | .compact => DeckBits
  | .zero => TreeBits Empty
  | .wide => TreeBits Level

theorem sizes (k : Kind) : #(Cells k) ≤ ℵ₁ := by
  have h := aleph0_lt_aleph_one.{0}.le
  have m : #I ≤ ℵ₁ := level_card.le
  have n := mk_nat.le.trans h
  have r : #RowBits ≤ ℵ₁ := prod h Ticket.small (prod h m n)
  have t (J : Type) (s : #J ≤ ℵ₁) : #(TreeBits J) ≤ ℵ₁ :=
    prod h fields_small (prod h n (Random.cut_size s))
  cases k
  · change #DeckBits ≤ _
    rw [DeckBits,mk_sum,lift_id,lift_id,mk_sum,lift_id,lift_id]
    exact add_le_of_le h r (add_le_of_le h (prod h r m) (prod h m n))
  · exact t _ (mk_le_aleph0.trans h)
  · exact t _ m

def pick {X : Type} (x : X) (p : X → Prop) :=
  if h : ∃! y, p y then h.exists.choose else x

theorem picks {X : Type} (x y : X) : pick x (fun z => y = z) = y := by
  have h : ∃! z, y = z := ⟨y,rfl,fun _ l => l.symm⟩
  rw [pick,dite_eq_left h]
  exact h.exists.choose_spec.symm

def bit (p : Prop) : Bool := if p then true else false
theorem bit_bool (b : Bool) : bit (b = true) = b := by cases b <;> simp [bit]

def readDeck (p : DeckBits → Prop) : Deck where
  active t i n := p (.inl (t,i,n))
  read t i n := pick Syntax.firstLimit (fun j => p (.inr (.inl ((t,i,n),j))))
  word i n := bit (p (.inr (.inr (i,n))))

theorem all_decks (d : Deck) : ∃ p, readDeck p = d := by
  let p : DeckBits → Prop := Sum.elim (fun z => d.active z.1 z.2.1 z.2.2)
    (Sum.elim (fun z => d.read z.1.1 z.1.2.1 z.1.2.2 = z.2) (fun z => d.word z.1 z.2 = true))
  exact ⟨p,by simp [readDeck,p,picks,bit_bool]⟩

variable {J : Type}

def emptyCut (J : Type) : Random.Cut J := ⟨∅,∅⟩
def tree (p : TreeBits J → Prop) : Input (Random.Condition (Random.cube J)) :=
  fun i => Random.fromCuts fun n => pick (emptyCut J) (fun t => p (i,n,t))

theorem all_trees (T : Input (Random.Condition (Random.cube J))) : ∃ p, tree p = T := by
  choose t h using fun i => Random.cut_onto (T i)
  refine ⟨fun z => t z.1 z.2.1 = z.2.2,?_⟩
  funext i
  simp only [tree,picks,h]

end
end Neutral.Jobs
