import Neutral.Deck
/-! Each finite four-row observation of the original request
appears in one live ticket of the sampled request. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

namespace Deck

theorem four (F : Fin 4 → O) (k n : ℕ) (i : R.J) (lt : ∀ j, F j < ω₁)
    (h : ∀ j, i ∈ R.slot (F j) n) :
    ∃ t : Ticket, ∀ j, t ∈ (sample R).slot (F j) n ∧
      ∀ u < k, (sample R).D t (F j) u = R.D i (F j) u := by
  let s : Ticket := ⟨fun j => Check.index (F j),n,k,fun j u => Check.index (R.D i (F j) u)⟩
  have a (j) : (s.cuts j).toOrd.val = F j := Check.index_val (lt j)
  have b (j) (u : Fin s.len) : (s.head j u).toOrd.val = R.D i (F j) u :=
    Check.index_val (((Request.good (h j)).2.1 u).trans (lt j))
  have fits : Ticket.Fits R s i := by
    intro j
    rw [a]
    exact ⟨h j,fun u => (b j u).symm⟩
  have ex : ∃ y, Ticket.Fits R s y := ⟨i,fits⟩
  have e : Ticket.pick R s = some ex.choose := dite_eq_left ex
  refine ⟨s,fun j => ?_⟩
  have z := ex.choose_spec j
  rw [a] at z
  refine ⟨(test (lt j)).mpr ⟨_,e,z.1⟩,?_⟩
  intro u l
  exact (congrFun (read_eq (lt j) z.1 e) u).trans ((z.2 ⟨u,l⟩).trans (b j ⟨u,l⟩))

def Agree (C D : LadderTable) (η : O) (k : ℕ) := ∀ u < k, C η u = D η u

theorem rows {Y : Set c.ToType} {n} (i : R.J) (m : i ∈ R.live a b Y n)
    (s : Y.Countable) (k : ℕ) :
    ∃ t ∈ (sample R).live a b Y n,
      Agree ((sample R).D t) (R.D i) (otp Y ω₁) k ∧
      Agree ((sample R).D t) (R.D i) (otp Y a) k ∧
      Agree ((sample R).D t) (R.D i) (otp Y b) k ∧
      Agree ((sample R).D t) (R.D i) (otp Y c) k := by
  let F : Fin 4 → O := ![otp Y ω₁,otp Y a,otp Y b,otp Y c]
  obtain ⟨t,h⟩ := four (R := R) F k n i (by
    intro j
    fin_cases j <;> exact count_otp s _) (by
    intro j
    fin_cases j
    · exact m.1
    · exact m.2.1
    · exact m.2.2.1
    exact m.2.2.2)
  exact ⟨t,⟨(h 0).1,(h 1).1,(h 2).1,(h 3).1⟩,(h 0).2,(h 1).2,(h 2).2,(h 3).2⟩

end Deck
end
end Neutral.Compact
