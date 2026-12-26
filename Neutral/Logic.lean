import Neutral.Mixed

/-! Closure of Moore's literal Π₂ sentences under positive connectives.
Each component gets its own universal ω candidate. No shared witness
or shared candidate is required in either direction of the equivalence. -/
namespace Neutral.Logic
open Moore Moore.Syntax Moore.Branches Cardinal Continuum.FiniteHeight Continuum.Language
noncomputable section

structure Claim where
  {U : Type}
  {E : Type}
  [fu : Fintype U]
  [fe : Fintype E]
  sentence : Sentence U E

attribute [instance] Claim.fu Claim.fe

namespace Claim
def TrueIn (p : Claim) : Prop := Holds p.sentence

abbrev Vars (p : Claim) := Unit ⊕ Option p.U ⊕ p.E
abbrev Input (p q : Claim) := Option (Option p.U ⊕ Option q.U)
abbrev Output (p q : Claim) := p.E ⊕ q.E
abbrev Both (p q : Claim) := Unit ⊕ Input p q ⊕ Output p q

def left (p q : Claim) : Vars p → Both p q :=
  Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl (some (.inl i))))
    (fun i => .inr (.inr (.inl i))))
def right (p q : Claim) : Vars q → Both p q :=
  Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl (some (.inr i))))
    (fun i => .inr (.inr (.inr i))))

def conjunction (p q : Claim) : Claim :=
  ⟨⟨.and (p.sentence.matrix.rename (left p q)) (q.sentence.matrix.rename (right p q))⟩⟩

def disjunction (p q : Claim) : Claim :=
  ⟨⟨.or (p.sentence.matrix.rename (left p q)) (q.sentence.matrix.rename (right p q))⟩⟩

def sat (p : Claim) (u : Option p.U → H) (e : p.E → H) : Prop :=
  p.sentence.matrix.eval mem (env u e)

variable (p q : Claim)
def splitL (u : Input p q → H) (i : Option p.U) := u (some (.inl i))
def splitR (u : Input p q → H) (i : Option q.U) := u (some (.inr i))
def combine (u : Option p.U → H) (v : Option q.U → H) : Input p q → H
  | none => mu
  | some x => Sum.elim u v x

theorem left_ok (u : Input p q → H) (e : Output p q → H) :
    (p.sentence.matrix.rename (left p q)).eval mem (env u e) ↔
      p.sat (splitL p q u) (e ∘ Sum.inl) := by
  rw [Matrix.eval_rename]
  have h : env u e ∘ left p q = env (splitL p q u) (e ∘ Sum.inl) := by
    funext x; rcases x with a|b|c <;> rfl
  rw [h]; rfl

theorem right_ok (u : Input p q → H) (e : Output p q → H) :
    (q.sentence.matrix.rename (right p q)).eval mem (env u e) ↔
      q.sat (splitR p q u) (e ∘ Sum.inr) := by
  rw [Matrix.eval_rename]
  have h : env u e ∘ right p q = env (splitR p q u) (e ∘ Sum.inr) := by
    funext x; rcases x with a|b|c <;> rfl
  rw [h]; rfl

@[simp] theorem conjunction_ok : (p.conjunction q).TrueIn ↔ p.TrueIn ∧ q.TrueIn := by
  change (∀ u : Input p q → H, ∃ e : Output p q → H,
    Matrix.eval mem (.and (p.sentence.matrix.rename (left p q))
      (q.sentence.matrix.rename (right p q))) (env u e)) ↔ _
  simp only [Matrix.eval_and,left_ok,right_ok]
  constructor
  · intro h
    constructor
    · intro u
      obtain ⟨e,a,_⟩ := h (combine p q u (fun _ => mu))
      exact ⟨e ∘ Sum.inl,a⟩
    · intro v
      obtain ⟨e,_,b⟩ := h (combine p q (fun _ => mu) v)
      exact ⟨e ∘ Sum.inr,b⟩
  · rintro ⟨a,b⟩ u
    obtain ⟨e,he⟩ := a (splitL p q u)
    obtain ⟨f,hf⟩ := b (splitR p q u)
    exact ⟨Sum.elim e f,he,hf⟩

@[simp] theorem disjunction_ok : (p.disjunction q).TrueIn ↔ p.TrueIn ∨ q.TrueIn := by
  change (∀ u : Input p q → H, ∃ e : Output p q → H,
    Matrix.eval mem (.or (p.sentence.matrix.rename (left p q))
      (q.sentence.matrix.rename (right p q))) (env u e)) ↔ _
  simp only [Matrix.eval_or,left_ok,right_ok]
  constructor
  · intro h
    by_cases a : p.TrueIn
    · exact .inl a
    unfold TrueIn Holds at a
    push Not at a
    obtain ⟨u,hu⟩ := a
    right
    intro v
    obtain ⟨e,hp|hq⟩ := h (combine p q u v)
    · exact (hu (e ∘ Sum.inl) hp).elim
    · exact ⟨e ∘ Sum.inr,hq⟩
  · rintro (a|b) u
    · obtain ⟨e,he⟩ := a (splitL p q u)
      exact ⟨Sum.elim e (fun _ => mu),.inl he⟩
    · obtain ⟨e,he⟩ := b (splitR p q u)
      exact ⟨Sum.elim (fun _ => mu) e,.inr he⟩
end Claim

def phi : Claim := ⟨Syntax.phi⟩
def psi : Claim := ⟨Syntax.psi⟩

@[simp] theorem phi_ok : phi.TrueIn ↔ Phi := Syntax.phi_iff
@[simp] theorem psi_ok : psi.TrueIn ↔ FixedPsi := Syntax.psi_iff

/-- No binary relation on μ supplies all reals in its rows. -/
def escape : Syntax.Q (Unit ⊕ Unit) :=
  let a : Syntax.Q (Unit ⊕ Unit) := .rel (.inl ()) 0 1
  let b : Syntax.Q (Unit ⊕ Unit) := .rel (.inr ()) 1 1
  .all 0 (.ex 1 (.and (.fin 1) (.neg (.and (.imp a b) (.imp b a)))))

def noch : Claim := ⟨close escape⟩

def rows (R : Syntax.Rel) (i : Level) : Set ℕ := {n | R i (number n)}
def diag (S : Syntax.Rel) : Set ℕ := {n | S (number n) (number n)}

theorem rows_onto : Function.Surjective rows := by
  intro a
  refine ⟨fun i j => ∃ n ∈ a i, number n = j,?_⟩
  funext i; ext k
  have inj : Function.Injective number :=
    fun m n e => (Bounded.Test.num_eq m n).mp (congrArg val e)
  simp [rows,inj.eq_iff]

theorem diag_onto : Function.Surjective diag := by
  intro s
  obtain ⟨R,hR⟩ := rows_onto (fun _ => s)
  refine ⟨R,?_⟩
  ext n
  exact Set.ext_iff.mp (congrFun hR (number n)) n

theorem escape_eval (u e : Unit → Syntax.Rel) :
    Syntax.Q.eval (Sum.elim u e) (fun _ => firstLimit) escape ↔
      ∀ i, rows (u ()) i ≠ diag (e ()) := by
  simp only [escape,Syntax.Q.eval,Function.update_self,Function.update_of_ne
    (show (0 : ℕ) ≠ 1 by decide), Sum.elim_inl,Sum.elim_inr,← iff_iff_implies_and_implies]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨j,hj,d⟩ eq
    obtain ⟨n,rfl⟩ := (finite_val _).mp hj
    exact d (Set.ext_iff.mp eq n)
  · intro h
    by_contra! a
    exact h (Set.ext fun n => a _ ((finite_val _).mpr ⟨n,rfl⟩))

@[simp] theorem noch_ok : noch.TrueIn ↔ Cardinal.continuum.{0} ≠ ℵ₁ := by
  change Holds (Syntax.close escape) ↔ _
  rw [Syntax.close_correct]
  simp only [escape_eval]
  have sz : #(Set ℕ) = 𝔠 := by rw [mk_set,mk_nat]; rfl
  constructor
  · intro h ch
    have le : #(Set ℕ) ≤ #Level := by rw [sz,level_card,ch]
    obtain ⟨j⟩ := (Cardinal.le_def _ _).mp le
    obtain ⟨R,hR⟩ := rows_onto (Function.invFun j)
    obtain ⟨e,he⟩ := h (fun _ => R)
    obtain ⟨i,hi⟩ := Function.invFun_surjective j.injective (diag (e ()))
    exact he i ((congrFun hR i).trans hi)
  · intro n u
    by_contra! b
    have onto : Function.Surjective (rows (u ())) := by
      intro s
      obtain ⟨S,e⟩ := diag_onto s
      obtain ⟨i,hi⟩ := b (fun _ => S)
      exact ⟨i,hi.trans e⟩
    have le := mk_le_of_surjective onto
    rw [sz,level_card] at le
    exact n (le_antisymm le aleph_one_le_continuum)

def leftSentence (a d : Claim) := a.disjunction (phi.conjunction d)
def rightSentence (b u : Claim) := (b.conjunction u).disjunction (psi.conjunction noch)

theorem exact_literal {a b d u : Claim} {T : TestFamily}
    (ha : a.TrueIn ↔ A T) (hd : d.TrueIn ↔ D) (hu : u.TrueIn ↔ U)
    (alm : A T → b.TrueIn → Cardinal.continuum.{0} = 2 ^ ℵ₁)
    (p : Holds (leftSentence a d).sentence) (q : Holds (rightSentence b u).sentence) :
    Cardinal.continuum.{0} = ℵ_ 2 := by
  change (leftSentence a d).TrueIn at p
  change (rightSentence b u).TrueIn at q
  simp only [leftSentence,rightSentence,Claim.conjunction_ok,Claim.disjunction_ok,
    ha,hd,hu,phi_ok,psi_ok,noch_ok] at p q
  exact exact_pair alm p q

end
end Neutral.Logic
