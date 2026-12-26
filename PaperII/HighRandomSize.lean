import PaperII.HighRandomChain

/-! # Size of the countable-range presentation -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral Cardinal Moore.Iteration
variable {θ τ : Cardinal.{0}} (t : Local.Traces P)


theorem cut_size (i : ℵ₀ ≤ τ) (l : #X ≤ τ) : #(Random.Cut X) ≤ τ := by
  have s : #(Finset X) ≤ τ := by
    rcases finite_or_infinite X with a|a
    · exact mk_le_aleph0.trans i
    exact (mk_finset_of_infinite X).trans_le l
  rw [Random.Cut,mk_sigma]
  apply (sum_le_sum _ (fun _ => τ) (fun _ => mk_le_aleph0.trans i)).trans
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le i s le_rfl

theorem val_size (h : θ.IsInaccessible) (s : #P ≤ θ) (cc : ChainCondition θ P) :
    #(Value P) ≤ θ := by
  have k := names_bound h.aleph0_lt.le le_rfl (powers h) s cc
    (show #Unit < θ from mk_le_aleph0.trans_lt h.aleph0_lt)
  exact (mk_le_of_injective (f := fun v : Value P => fun _ : Unit => v)
    (fun _ _ e => congrFun e ())).trans k

abbrev Label (P X : Type) [Preorder P] := ℕ × Random.Cut X × Value P
abbrev Words (P X : Type) [Preorder P] := {s : Set (Label P X) // #s ≤ ℵ₀}

def record (x : Cond P X) : Words P X :=
  let A := {u | ∃ (n : ℕ) (p : P), ((x.event n).val u).atCond p}
  let E (v : ℕ × Random.Cut X) := (v.1,v.2,(x.event v.1).val v.2)
  ⟨E '' (Set.univ ×ˢ A),le_aleph0_iff_set_countable.mpr
    (((countable_univ (α := ℕ)).prod x.small).image E)⟩

theorem determined {x y : Cond P X} (k : record x = record y) (n : ℕ) (u : Random.Cut X)
    (p : P) (h : ((x.event n).val u).atCond p) : ((y.event n).val u).atCond p := by
  have m : (n,u,(x.event n).val u) ∈ (record x).val :=
    ⟨(n,u),⟨trivial,n,p,h⟩,rfl⟩
  rw [k] at m
  obtain ⟨⟨i,v⟩,_,g⟩ := m
  obtain ⟨rfl,b⟩ := Prod.mk.inj g
  obtain ⟨rfl,d⟩ := Prod.mk.inj b
  exact (congrArg (fun w : Value P => w.atCond p) d).mpr h

theorem inj : Function.Injective (fun x : Cond P X => (x.stem,record x)) := by
  intro x y g
  obtain ⟨l,k⟩ := Prod.mk.inj g
  have a : x.event = y.event := by
    funext n
    have e : (x.event n).val = (y.event n).val :=
      funext fun u => Value.ext fun p => ⟨determined k _ _ _,determined k.symm _ _ _⟩
    generalize x.event n = a, y.event n = b at e ⊢
    cases a
    cases b
    cases e
    rfl
  cases x
  cases y
  cases l
  cases a
  rfl

theorem size (h : θ.IsInaccessible) (s : #P ≤ θ) (cc : ChainCondition θ P)
    (b : θ ≤ τ) (u : #X ≤ τ) (d : τ ^ ℵ₀ ≤ τ) : #(Cond P X) ≤ τ := by
  have i := h.aleph0_lt.le.trans b
  have k : #(Label P X) ≤ τ := by
    simp only [Label,mk_prod,lift_id]
    exact mul_le_of_le i (mk_nat.le.trans i)
      (mul_le_of_le i (cut_size i u) ((val_size h s cc).trans b))
  have l : #(Words P X) ≤ τ := (mk_bounded_set_le _ _).trans
    ((power_le_power_right (max_le k i)).trans d)
  apply (mk_le_of_injective inj).trans
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le i (s.trans b) l

end
end PaperII.HighRandom
