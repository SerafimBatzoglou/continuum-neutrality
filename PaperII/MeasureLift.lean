import PaperII.Measures

/-! # Lifting a measure through a small forcing

Each Boolean-valued subset of κ is constant in Boolean truth value
on some ground measure-one set. The common value gives its membership
in the extension ultrafilter. This handles new subsets as well as old
ones, without a separate lifting theorem for elementary embeddings.
-/
namespace PaperII
open Cardinal Continuum Value Set
noncomputable section

/-- A name for an ultrafilter given on all Boolean-valued subsets.
Completeness is for arbitrary families of names indexed below κ.
The local monotonicity law includes substitutivity below a condition. -/
structure MeasureName (P : Type) [Preorder P] (κ : Cardinal.{0}) where
  test : (Index κ → Value P) → Value P
  const : ∀ z, test (fun _ => z) = z
  localMono : ∀ p : P, ∀ x y : Index κ → Value P,
    (∀ q ≤ p, ∀ i, (x i).atCond q → (y i).atCond q) →
    (test x).atCond p → (test y).atCond p
  flip : ∀ x, test (fun i => (x i)ᶜ) = (test x)ᶜ
  complete : ∀ {J : Type}, #J < κ → ∀ f : J → Index κ → Value P,
    test (fun i => ⨅ j, f j i) = ⨅ j, test (f j)
  point : ∀ p : P, ∀ x : Index κ → Value P,
    (∀ q ≤ p, ∀ i j, (x i).atCond q → (x j).atCond q → i = j) → ¬ (test x).atCond p

namespace Measure
variable {κ : Cardinal.{0}} (m : Measure κ) {P : Type} [Preorder P] (small : #P < κ)

def lift (small : #P < κ) (x : Index κ → Value P) : Value P where
  atCond p := {i | (x i).atCond p} ∈ m.U
  down h e := m.upward e fun i hi => (x i).down h hi
  regular {p} d := by
    apply m.upward (m.homogeneous small (fun q => {i | (x i).atCond q}))
    intro i hi
    apply (x i).regular
    intro q l
    obtain ⟨r,hr,g⟩ := d q l
    exact ⟨r,hr,(hi r).mpr g⟩

theorem constant (x : Index κ → Value P) :
    {i | x i = m.lift small x} ∈ m.U := by
  apply m.upward (m.homogeneous small (fun q => {i | (x i).atCond q}))
  exact fun _ h => Value.ext fun p => h p

theorem choose {x : Index κ → Value P} {v : Value P} (h : {i | x i = v} ∈ m.U) :
    m.lift small x = v := by
  obtain ⟨i,e,w⟩ := m.inhabited (m.meet (m.constant small x) h)
  exact (show x i = m.lift small x from e).symm.trans w

def name (small : #P < κ) : MeasureName P κ where
  test := m.lift small
  const z := m.choose small (m.upward (m.constant small fun _ => z) (fun _ _ => rfl))
  localMono p _ _ h e := m.upward e (fun i u => h p le_rfl i u)
  flip x := m.choose small (m.upward (m.constant small x) (fun _ e => congrArg (fun v : Value P => vᶜ) e))
  complete {J} l f := by
    apply m.choose small
    apply m.upward (m.complete l (fun j => {i | f j i = m.lift small (f j)})
      (fun j => m.constant small (f j)))
    intro i hi
    exact congrArg iInf (funext fun j => mem_iInter.mp hi j)
  point p x h u := by
    obtain ⟨i,hi⟩ := m.inhabited (s := {i | (x i).atCond p}) u
    exact m.free i (m.upward (s := {i | (x i).atCond p}) u fun j hj => h p le_rfl j i hj hi)

theorem extendsOld (s : Set (Index κ)) :
    (m.name small).test (fun i => Value.const P (i ∈ s)) = Value.const P (s ∈ m.U) := by
  apply Value.ext
  intro p
  rfl

end Measure

theorem Ground.afterCH {θ : Cardinal.{0}} (h : Ground θ) :
    Neutral.Long.Source θ (fun κ => Measurable κ ∧
      Continuum.Preparation.Preserved Neutral.Adjust.Begin κ ∧
      Nonempty (MeasureName Neutral.Adjust.Begin κ)) := by
  obtain ⟨hi,large,many⟩ := Neutral.Adjust.source h.source
  refine ⟨hi,fun _ m => m.1.some.inaccessible,?_⟩
  intro ρ l
  obtain ⟨κ,k,r,u,small⟩ := many ρ l
  have g := u.some.inaccessible
  exact ⟨κ,k,r,u,Moore.Iteration.preserved_above g.isRegular g.aleph0_lt
    (Neutral.Long.Weak.small_chain small) le_rfl,⟨u.some.name small⟩⟩

end
end PaperII
