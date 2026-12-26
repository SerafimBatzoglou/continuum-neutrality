import Neutral.Traces
import Moore.PsiSchedule

/-! At most λ many full ladder names suffice even if λ^ℵ₁ > λ.
A label stores the condition and countable trace of the four rows.
For every label with a valid completion we select *one* such completion.
The condition in the label makes this choice independent of the request. -/
namespace Neutral.Local
open Moore Moore.Iteration Moore.PsiBool Set Cardinal
open Continuum (Index Value)
open scoped Classical
noncomputable section

abbrev Four := Fin 4 → Mu
abbrev Bits (d : Four) := Σ j : Fin 4, ℕ × ↥(Iio (d j))

theorem row_count : ∀ d : Mu, Countable ↥(Iio d) := by
  unfold Mu Index
  rw [ord_aleph]
  exact fun i => (Branches.initial_countable i).to_subtype

instance (d : Four) : Countable (Bits d) := by
  have : ∀ j, Countable ↥(Iio (d j)) := fun j => row_count _
  unfold Bits
  infer_instance

variable {P : Type} [Preorder P] {τ : Cardinal.{0}}

abbrev Label (P : Type) := Σ d : Four, P × Codes P (Bits d)
def row (C : Iteration.Table P) (d : Four) (b : Bits d) :=
  C (d b.1,b.2.1,b.2.2.val)

def Fits (l : Label P) (C : Iteration.Table P) : Prop :=
  Ladder C ∧ ∀ b, Stable l.2.1 (interpret l.2.2 b) (row C l.1 b)

omit [Preorder P] in
theorem label_size (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #P ≤ τ) :
    #(Label P) ≤ τ := by
  have h := aleph0_lt_aleph_one.le.trans inf
  have f : #Four ≤ τ := by
    rw [Four,mk_arrow,lift_id,lift_id,mk_fin,Mu,Index,mk_ord_toType]
    exact (power_le_power_left (aleph0_pos.trans_le aleph0_lt_aleph_one.le).ne'
      natCast_le_aleph0).trans ((power_le_power_right inf).trans pow)
  have sub (d : Four) : #(P × Codes P (Bits d)) ≤ τ := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' size (small h pow size)).trans_eq (mul_eq_self h)
  rw [Label,mk_sigma]
  apply (sum_le_sum _ (fun _ => τ) sub).trans
  rw [sum_const,lift_id,lift_id]
  exact (mul_le_mul' f le_rfl).trans_eq (mul_eq_self h)

def Matches (q : P) (C D : Iteration.Table P) (d : Four) : Prop :=
  ∀ j, Order.IsSuccLimit (d j).toOrd.val → ∀ n i,
    Stable q (C (d j,n,i)) (D (d j,n,i))

theorem sameRows {l : Label P} {C D : Iteration.Table P} (c : Fits l C) (e : Fits l D) :
    Matches l.2.1 C D l.1 := by
  intro j lim n i r hr
  by_cases h : i < l.1 j
  · let b : Bits l.1 := ⟨j,n,i,h⟩
    exact (c.2 b r hr).symm.trans (e.2 b r hr)
  · exact iff_of_false (fun a => h ((c.1 _ lim r).2.2.1 n i a))
      (fun a => h ((e.1 _ lim r).2.2.1 n i a))

def LocalCatalog (L : Index τ → Iteration.Table P) : Prop :=
  (∀ i, Ladder (L i)) ∧ ∀ C, Ladder C → ∀ (d : Four) (p : P),
    ∃ q ≤ p, ∃ i, Matches q C (L i) d

theorem catalog (h : Traces P) (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #P ≤ τ) :
    ∃ L : Index τ → Iteration.Table P, LocalCatalog L := by
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp ((label_size inf pow size).trans_eq (mk_ord_toType τ).symm)
  obtain ⟨D,g⟩ := exists_ladder P
  have choose (i : Index τ) : ∃ E : Iteration.Table P, Ladder E ∧
      ∀ l : Label P, f l = i → (∃ C, Fits l C) → Fits l E := by
    by_cases h' : ∃ l C, f l = i ∧ Fits l C
    · obtain ⟨l,C,rfl,b⟩ := h'
      exact ⟨C,b.1,fun l' e _ => f.injective e ▸ b⟩
    exact ⟨D,g,fun l e ⟨C,c⟩ => (h' ⟨l,C,e,c⟩).elim⟩
  choose L good spec using choose
  refine ⟨L,good,?_⟩
  intro C gC d p
  obtain ⟨q,hq,t,b⟩ := local_name h (row C d) p
  let l : Label P := ⟨d,q,t⟩
  have c : Fits l C := ⟨gC,b⟩
  exact ⟨q,hq,f l,sameRows c (spec _ _ rfl ⟨C,c⟩)⟩

end
end Neutral.Local
