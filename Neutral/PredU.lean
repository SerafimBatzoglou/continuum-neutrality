import Neutral.Pred
namespace Neutral.Pred
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded
open Continuum.FiniteHeight Continuum.Language
noncomputable section

abbrev SlotU := Unit ⊕ Option (Fin 2) ⊕ Fin 5
def vars : ℕ → SlotU
  | 1 => .inr (.inl none)
  | 5 => .inr (.inl (some 0))
  | 6 => .inr (.inl (some 1))
  | 17 => .inr (.inr 0)
  | 18 => .inr (.inr 1)
  | 20 => .inr (.inr 2)
  | 21 => .inr (.inr 3)
  | 22 => .inr (.inr 4)
  | _ => .inl ()

def matrix : Bounded.Test :=
  .imp guard (.and Moore.Arithmetic.check (.and total rawTest))

def sentence : Sentence (Fin 2) (Fin 5) :=
  ⟨.imp (.omega (vars 1)) (matrix.compile vars)⟩

abbrev vals (u : Option (Fin 2) → H) (e : Fin 5 → H) := env u e ∘ vars

theorem matrix_iff (u : Option (Fin 2) → H) (e : Fin 5 → H) :
    sentence.matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 → IsTable (tableOf (u (some 0))) →
        Moore.Arithmetic.Valid (vals u e) ∧ (∃ len, Length (e 2) len) ∧ Raw (vals u e)) := by
  unfold sentence
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff,Bounded.Test.compile_ok]
  apply forall_congr'
  intro ho
  have hm : vals u e 0 = mu := rfl
  have h : vals u e 1 = zeroHeight 1 := ho
  simp only [matrix,Bounded.Test.eval,guard_ok _ hm h,Moore.Arithmetic.check_eval h,
    total_ok _ hm h,raw_ok _ hm h]
  rfl

theorem sentence_iff : Holds sentence ↔ Neutral.U := by
  constructor
  · intro h C g X
    obtain ⟨t,ht,ok⟩ := represent_table C
    obtain ⟨x,hx⟩ := data_onto X
    let u : Option (Fin 2) → H := Matrix.add (fun i => if i = 0 then t else x) (zeroHeight 1)
    obtain ⟨e,he⟩ := h u
    obtain ⟨a,⟨len,l⟩,r⟩ := (matrix_iff u e).mp he rfl (ok.mpr g)
    have out := (raw_iff (v := vals u e) g ht l a).mp r
    change Prediction C (data x) _ _ at out
    rw [hx] at out
    exact ⟨_,_,out⟩
  · intro h u
    by_cases g : IsTable (tableOf (u (some 0)))
    · obtain ⟨C,hC,ht⟩ := g.realize
      obtain ⟨f,z,hf⟩ := h C hC (data (u (some 1)))
      obtain ⟨len,bits,rfl⟩ := word_onto f
      obtain ⟨t,l⟩ := length_onto len
      obtain ⟨b,rfl⟩ := data_onto bits
      obtain ⟨w,rfl⟩ := data_onto z
      obtain ⟨p,m,ok⟩ := Check.Arithmetic.laws_exist
      let e : Fin 5 → H := fun i =>
        if i = 0 then p else if i = 1 then m else if i = 2 then t else if i = 3 then b else w
      have a : Moore.Arithmetic.Valid (vals u e) := ok
      exact ⟨e,(matrix_iff u e).mpr fun _ _ =>
        ⟨a,⟨len,l⟩,(raw_iff (v := vals u e) hC ht.symm l a).mpr hf⟩⟩
    · exact ⟨fun _ => mu,(matrix_iff _ _).mpr fun _ h => (g h).elim⟩

def uClaim : Logic.Claim := ⟨sentence⟩
theorem u_ok : uClaim.TrueIn ↔ Neutral.U := sentence_iff

end
end Neutral.Pred
