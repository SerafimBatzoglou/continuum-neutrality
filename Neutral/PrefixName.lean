import Neutral.Total

/-! Actual Boolean names for the ladder and the real at each limit.
A totally proper prefix admits simultaneous ground decisions of each
individual pair. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open Value (some_at)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P]

structure Input (P : Type) [Preorder P] where
  C : I × ℕ × I → Value P
  good : ∀ δ, AtLimit δ → ∀ p : P,
    (∀ n, (⨆ i, C (δ,n,i)).atCond p) ∧
    (∀ n i j, (C (δ,n,i)).atCond p → (C (δ,n,j)).atCond p → i = j) ∧
    (∀ n i, (C (δ,n,i)).atCond p → i < δ) ∧
    (∀ n m, n < m → ∀ i j, (C (δ,n,i)).atCond p → (C (δ,m,j)).atCond p → i < j) ∧
    ∀ b < δ, (⨆ n, ⨆ i : Ici b, C (δ,n,i.val)).atCond p
  X : I → ℕ → Value P

abbrev Row (δ : I) := Ladder δ × Word

namespace Input
variable (N : Input P) {δ : I}

def fixes (p : P) (y : Row δ) : Prop :=
  (∀ n, (N.C (δ,n,y.1.seq n)).atCond p) ∧
  ∀ n, (if y.2 n then N.X δ n else (N.X δ n).no).atCond p

theorem down {p q : P} (le : q ≤ p) {y : Row δ} (a : N.fixes p y) : N.fixes q y :=
  ⟨fun n => Value.down _ le (a.1 n),fun n => Value.down _ le (a.2 n)⟩

theorem unique (h : AtLimit δ) {p : P} {x y : Row δ} (a : N.fixes p x)
    (b : N.fixes p y) : x = y := by
  apply Prod.ext
  · have eq := funext fun n => (N.good δ h p).2.1 n _ _ (a.1 n) (b.1 n)
    have inj : Function.Injective (@Ladder.seq δ) := by
      rintro ⟨u,_,_,_⟩ ⟨v,_,_,_⟩ e
      cases e
      rfl
    exact inj eq
  funext n
  have r := a.2 n
  have s := b.2 n
  cases e : x.2 n <;> cases d : y.2 n <;> simp only [e,d,Bool.false_eq_true,
    ite_false,ite_true] at r s ⊢
  · exact (r p le_rfl s).elim
  · exact (s p le_rfl r).elim

theorem decide (tot : Total P) (h : AtLimit δ) : Dense {p | ∃ y : Row δ, N.fixes p y} := by
  let D (n : ℕ) := {p : P | (∃ i, (N.C (δ,n,i)).atCond p) ∧
    ((N.X δ n).atCond p ∨ (N.X δ n).no.atCond p)}
  have d (n) : Dense (D n) := by
    intro p
    obtain ⟨q,l,i,m⟩ := (some_at ..).mp ((N.good _ h p).1 n) p le_rfl
    by_cases a : ∃ r ≤ q, (N.X δ n).atCond r
    · obtain ⟨r,u,b⟩ := a
      exact ⟨r,u.trans l,⟨i,Value.down _ u m⟩,.inl b⟩
    exact ⟨q,l,⟨i,m⟩,.inr (fun r u b => a ⟨r,u,b⟩)⟩
  intro p
  obtain ⟨q,l,e⟩ := together tot D d p
  have step (n) : (∃ i, (N.C (δ,n,i)).atCond q) ∧
      ∃ b : Bool, (if b then N.X δ n else (N.X δ n).no).atCond q := by
    obtain ⟨r,⟨⟨i,m⟩,k⟩,u⟩ := e n
    refine ⟨⟨i,Value.down _ u m⟩,?_⟩
    exact k.elim (fun a => ⟨true,Value.down _ u a⟩) (fun a => ⟨false,Value.down _ u a⟩)
  choose y a using fun n => (step n).1
  choose x b using fun n => (step n).2
  obtain ⟨_,_,lo,inc,high⟩ := N.good _ h q
  have strict : StrictMono y := fun n m e => inc n m e _ _ (a n) (a m)
  refine ⟨q,l,⟨⟨y,strict,fun i => lo i _ (a i),?_⟩,x⟩,a,b⟩
  intro i hi
  obtain ⟨r,k,n,m⟩ := (some_at ..).mp (high i hi) q le_rfl
  obtain ⟨s,u,j,z⟩ := (some_at ..).mp m r le_rfl
  have eq := (N.good _ h s).2.1 n _ _ z (Value.down _ (u.trans k) (a n))
  exact ⟨n+1,(show i ≤ j.val from j.property).trans_lt (eq.trans_lt (strict n.lt_succ_self))⟩

end Input
end
end Neutral.ListStep.Prefix
