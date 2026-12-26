import Neutral.Ticket
/-! The sampled deck has only the slots and ladder values of the
selected representatives below the first uncountable ordinal. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

theorem Request.good {η n i} (m : i ∈ R.slot η n) : LadderAt (R.D i) η :=
  (R.row η n Unit (fun _ => i) (fun _ => m)).good ()

namespace Deck
variable {t : Ticket} {η : O} {n : ℕ}

theorem test (l : η < ω₁) :
    t ∈ (deck R).slot η n ↔ ∃ i, Ticket.pick R t = some i ∧ i ∈ R.slot η n := by
  simp only [slot,mem_ofPred_eq,deck,Ticket.active,Check.index_val l,l,true_and]

theorem read_eq (l : η < ω₁) {i : R.J} (m : i ∈ R.slot η n)
    (p : Ticket.pick R t = some i) : (deck R).D t η = R.D i η := by
  funext k
  simp only [D,deck,Ticket.read,p,Check.index_val l]
  exact Check.index_val (((Request.good m).2.1 k).trans l)

theorem valid (R : Request) : Valid (deck R) := by
  constructor
  · intro η n k u t h
    have l : η < ω₁ := h.1
    obtain ⟨i,m,b⟩ := (test l).mp h
    exact (test l).mpr ⟨i,m,R.more _ u b⟩
  intro η n
  let S := (deck R).slot η n
  have lt (t : S) : η < ω₁ := t.property.1
  choose f p h using fun t : S => (test (lt t)).mp t.property
  have e (t : S) := read_eq (lt t) (h t) (p t)
  have z := R.row η n S f h
  refine ⟨?_,?_,?_⟩
  · intro t
    change LadderAt ((deck R).D t.val) η
    simpa only [LadderAt,e t] using (show LadderAt (R.D (f t)) η from z.good t)
  · intro k
    apply (z.finite k).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨t,congrFun (e t).symm k⟩
  intro ξ low
  obtain ⟨k,u⟩ := z.reach ξ low
  exact ⟨k,fun t => (u t).trans_eq (congrFun (e t).symm k)⟩

abbrev sample (R : Request) := request (deck R) (valid R)

theorem word_eq (R : Request) (l : η < ω₁) : (sample R).word η = R.word η :=
  congrArg R.word (Check.index_val l)

end Deck
end
end Neutral.Compact
