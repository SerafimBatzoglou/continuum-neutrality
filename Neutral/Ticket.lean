import Neutral.Compress
/-! A ticket specifies four countable rows, the budget and one
finite prefix per row. At most ω₁ tickets are needed. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

structure Ticket where
  cuts : Fin 4 → I
  budget : ℕ
  len : ℕ
  head : Fin 4 → Fin len → I

namespace Ticket
theorem small : #Ticket ≤ ℵ₁ := by
  have h := aleph0_lt_aleph_one.{0}.le
  have f (k : ℕ) : #(Fin k → I) ≤ ℵ₁ := by
    rw [mk_arrow,mk_fin,Cardinal.lift_id,Cardinal.lift_id,Branches.level_card]
    exact power_nat_le h
  let A := Σ k : ℕ, Fin 4 → Fin k → I
  have s : #A ≤ ℵ₁ := by
    dsimp only [A]
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    refine (mul_le_mul' (mk_nat.le.trans h) ?_).trans_eq (mul_eq_self h)
    apply ciSup_le'
    intro k
    rw [mk_arrow,mk_fin,Cardinal.lift_id,Cardinal.lift_id]
    exact (power_le_power_right (f k)).trans (power_nat_le h)
  let code (t : Ticket) : (Fin 4 → I) × ℕ × A := (t.cuts,t.budget,⟨t.len,t.head⟩)
  have inj : Function.Injective code := by
    rintro ⟨c,j,k,u⟩ ⟨d,g,m,v⟩ e
    cases e
    rfl
  apply (mk_le_of_injective inj).trans
  exact Continuum.Iteration.ListName.prod h (f 4)
    (Continuum.Iteration.ListName.prod h (mk_nat.le.trans h) s)

def Fits (R : Request) (t : Ticket) (i : R.J) :=
  ∀ j, i ∈ R.slot (t.cuts j).toOrd.val t.budget ∧
    ∀ k : Fin t.len, R.D i (t.cuts j).toOrd.val k = (t.head j k).toOrd.val

def pick (R : Request) (t : Ticket) : Option R.J :=
  if h : ∃ i, Fits R t i then some h.choose else none

def active (R : Request) (t : Ticket) (d : I) (n : ℕ) :=
  ∃ i, pick R t = some i ∧ i ∈ R.slot d.toOrd.val n

def read (R : Request) (t : Ticket) (d : I) (k : ℕ) :=
  match pick R t with
  | none => Syntax.firstLimit
  | some i => Check.index (R.D i d.toOrd.val k)

end Ticket

structure Deck where
  active : Ticket → I → ℕ → Prop
  read : Ticket → I → ℕ → I
  word : I → Word

namespace Deck

def deck (R : Request) : Deck where
  active := Ticket.active R
  read := Ticket.read R
  word i := R.word i.toOrd.val

def D (d : Deck) (t : Ticket) : LadderTable :=
  fun η k => (d.read t (Check.index η) k).toOrd.val

def slot (d : Deck) (η : O) (n : ℕ) := {t | η < ω₁ ∧ d.active t (Check.index η) n}

structure Valid (d : Deck) : Prop where
  more : ∀ η, Monotone (d.slot η)
  rows : ∀ η n, Row (d.D ∘ (Subtype.val : d.slot η n → Ticket)) η

def request (d : Deck) (v : Valid d) : Request where
  J := Ticket
  D := d.D
  word η := d.word (Check.index η)
  slot := d.slot
  more := v.more
  row := by
    intro η n ι e h
    have z := v.rows η n
    refine ⟨fun i => z.good ⟨_,h i⟩,fun k => (z.finite k).subset ?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨⟨_,h i⟩,rfl⟩
    intro ξ l
    obtain ⟨k,b⟩ := z.reach ξ l
    exact ⟨k,fun i => b ⟨_,h i⟩⟩

end Deck
end
end Neutral.Compact
