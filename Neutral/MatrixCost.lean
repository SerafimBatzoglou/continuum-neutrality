import Neutral.TrialCC
/-! A directed family of finite conditions gives color trials
satisfying all finite probability bounds. These bounds are phrased
only in terms of the old cost matrix. -/
namespace Neutral.Random
open MeasureTheory Set Filter Moore.FS Moore.Fiber
open Continuum (Value Compatible)
open scoped Classical
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Type} {T : NamedTree (Condition μ) X}
  {p q : Condition μ} {x y z : X}
open Moore.Branches
variable {lab : X ↪ Level}

def earlier (lab : X ↪ Level) (f : ℕ → X → ℕ) (n : ℕ) (y : X) :=
  {x | lab x < lab y ∧ f n x = f n y}

def Cheap (w : X → X → ℝ) (lab : X ↪ Level) (f : ℕ → X → ℕ) :=
  ∀ n y, ∀ d : Finset (earlier lab f n y), ∑ i ∈ d, w i.val y < budget n

namespace Trial
variable {G : Set (Trial T lab)}

structure Meets (G : Set (Trial T lab)) : Prop where
  dir : DirectedOn (· ≥ ·) G
  hits : ∀ x n, ∃ p ∈ G, p ∈ has x n

theorem total (h : Meets G) : ∃ f, Cheap (cost T) lab f := by
  choose a m k v using h.hits
  let f n x := k x n
  refine ⟨f,?_⟩
  intro n y d
  let e (x : X) : Entry X := (x,n,f n x)
  have find (s : Finset X) :
      ∃ p ∈ G, e y ∈ p.s ∧ ∀ x ∈ s, e x ∈ p.s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,m y n,v y n,by simp⟩
    | @insert x t _ ih =>
      obtain ⟨p,u,b,c⟩ := ih
      obtain ⟨q,l,r,w⟩ := h.dir _ u _ (m x n)
      have pr : p.s ⊆ q.s := r
      have qr : (a x n).s ⊆ q.s := w
      exact ⟨q,l,pr b,fun i l => (Finset.mem_insert.mp l).elim
        (fun eq => eq.symm ▸ qr (v x n)) (fun u => pr (c i u))⟩
  obtain ⟨p,_,t,z⟩ := find (d.image Subtype.val)
  let j (x : earlier lab f n y) := e x.val
  have inj : Function.Injective j :=
    fun _ _ s => Subtype.ext (congrArg Prod.fst s)
  have sub : d.image j ⊆ p.s := by
    intro x m
    obtain ⟨r,s,rfl⟩ := Finset.mem_image.mp m
    exact z _ (Finset.mem_image_of_mem _ s)
  have l := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun u _ _ => charge_nonneg (T := T) (lab := lab) (e y) u)).trans_lt (p.ok _ t)
  rw [Finset.sum_image inj.injOn] at l
  have eq (i) : charge T lab (e y) (j i) = cost T i.val y :=
    ite_eq_left ⟨Prod.ext rfl i.property.2,i.property.1⟩
  simp_rw [eq] at l
  exact l
end Trial
end
end Neutral.Random
