import Neutral.Encode
/-! Simultaneous bit representation. Even positions select the output gates.
Odd positions cover the entire forest, with repetitions allowed. -/
namespace Neutral.Probability
open Moore Moore.Reading MeasureTheory Set
open scoped Classical
noncomputable section
variable {Ω : Type*} {R : Input Ω} {δ : I}

namespace Circuit
variable (c : ℕ → Circuit R δ)
theorem layout : ∃ u : ℕ → Nodes c, Function.Surjective u ∧
    ∀ k, u (2*k) = ⟨k,(c k).root⟩ := by
  have : Nonempty (Nodes c) := ⟨0,(c 0).root⟩
  obtain ⟨e,p⟩ := exists_surjective_nat (Nodes c)
  refine ⟨fun i => if i % 2 = 0 then ⟨i / 2, (c (i / 2)).root⟩ else e (i / 2),?_,?_⟩
  · intro a
    obtain ⟨n,rfl⟩ := p a
    refine ⟨2*n+1,?_⟩
    simp only [show (2*n+1) % 2 ≠ 0 by omega,↓reduceIte,show (2*n+1)/2 = n by omega]
  · intro k
    simp only [show (2*k) % 2 = 0 by omega,↓reduceIte]
    exact congrArg (fun i => (⟨i, (c i).root⟩ : Nodes c)) (show 2*k/2 = k by omega)

def Y (x : Ω) (b : Nodes c) : Prop := (c b.1).yes x b.2
def G (b : Nodes c) := (c b.1).gate b.2
def H (b : Nodes c) := (c b.1).rank b.2

theorem drop (a b : Nodes c) (h : edge c a b) : H c b < H c a := by
  rcases a with ⟨j,a⟩
  rcases b with ⟨i,b⟩
  obtain ⟨e,l⟩ := h
  subst i
  exact (c j).decrease _ _ l

theorem truth_forest (x : Ω) (a : Nodes c) :
    Y c x a ↔ ¬ (G c a).eval R x ∧ ¬ ∃ b, edge c a b ∧ Y c x b := by
  rcases a with ⟨j,a⟩
  rw [children]
  exact (c j).truth x a

theorem pack : ∃ r : Word, ∀ x : Ω, Code.Eval (R.C x) (past (R.X x) δ) r
    (fun k => decide ((c k).yes x (c k).root)) := by
  obtain ⟨u,h,s⟩ := layout c
  obtain ⟨T⟩ := Tape.exists_tape (G c ∘ u)
  let E := fun i j => edge c (u i) (u j)
  refine ⟨T.real E, fun x => ⟨T.v,H c ∘ u, fun i => decide (Y c x (u i)),
    T.valid E _ (fun i j => drop c (u i) (u j)),?_,?_⟩⟩
  · intro i
    rw [decide_eq_true_eq,T.leaf_eval,truth_forest]
    refine and_congr_right fun _ => not_congr ?_
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨b,p,q⟩
      obtain ⟨j,rfl⟩ := h b
      exact ⟨j,(T.get E 2 i j).mpr p,q⟩
    · rintro ⟨j,p,q⟩
      exact ⟨u j,(T.get E 2 i j).mp p,q⟩
  · intro k
    simp only [s]
    rfl
end Circuit

theorem ground_code {F : Ω → Word} (h : BitMeas (R.earlier δ) F) :
    ∃ r : Word, ∀ x, Code.Eval (R.C x) (past (R.X x) δ) r (F x) := by
  choose c hc using fun k => (show ∃ c : Circuit R δ, ∀ x, c.yes x c.root ↔ F x k = true
    from represent (h k))
  obtain ⟨r,p⟩ := Circuit.pack c
  refine ⟨r,fun x => ?_⟩
  have e : (fun k => decide ((c k).yes x (c k).root)) = F x := by
    funext k
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hc k x)
  exact e ▸ p x
end
end Neutral.Probability
