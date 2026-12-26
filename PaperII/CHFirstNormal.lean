import PaperII.Measures
import PaperII.CHFirstCapacity

/-! # Normalized measures and regularity for gaps

We require only a nonprincipal complete ultrafilter at the outset.
A minimal unbounded function modulo it supplies regressive constancy,
including simultaneously for fewer than κ many parameters.
-/
namespace PaperII.CHFirst
open Set Filter Cardinal Continuum Ordinal
open scoped Classical
noncomputable section

variable {κ : Cardinal.{0}}

structure Normal (κ : Cardinal.{0}) extends Measure κ where
  regress : ∀ f : Index κ → Index κ, ∃ x, {i | f i < i → f i = x} ∈ U

theorem normalize (m : Measure κ) : Nonempty (Normal κ) := by
  let R (f g : Index κ → Index κ) := {i | f i < g i} ∈ m.U
  have wf : WellFounded R := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨f,h⟩
    have d := m.complete (mk_nat.trans_lt m.uncountable) (fun n => {i | f (n+1) i < f n i}) h
    obtain ⟨i,g⟩ := m.inhabited d
    exact (wellFounded_iff_isEmpty_descending_chain.mp
      (wellFounded_lt (α := Index κ))).elim ⟨fun n => f n i,fun n => mem_iInter.mp g n⟩
  let high := {f : Index κ → Index κ | ∀ j, {i | j < f i} ∈ m.U}
  obtain ⟨f,u,l⟩ := wf.has_min high ⟨id,m.tail⟩
  have c : ∀ {g}, R g f → ∃ x, {i | g i = x} ∈ m.U := by
    intro g t
    have k : ¬∀ j, {i | j < g i} ∈ m.U := fun w => l g w t
    obtain ⟨j,d⟩ := not_forall.mp k
    by_cases z : {i | g i = j} ∈ m.U
    · exact ⟨j,z⟩
    obtain ⟨q,b,k,d'⟩ := m.inhabited (m.meet (Ultrafilter.compl_mem_iff_notMem.mpr z)
      (m.meet (Ultrafilter.compl_mem_iff_notMem.mpr d)
        (m.homogeneous (Neutral.Long.past_small j) (fun a => {i | g i = a.val}))))
    have lt : g q < j := lt_of_le_of_ne (le_of_not_gt k) b
    exact ⟨g q,(d' ⟨g q,lt⟩).mp rfl⟩
  let M : Measure κ :=
    { uncountable := m.uncountable
      U := Ultrafilter.map f m.U
      free := by
        intro i h
        obtain ⟨j,a,b⟩ := m.inhabited (m.meet (Ultrafilter.mem_map.mp h) (u i))
        exact (show i < f j from b).ne (mem_singleton_iff.mp a).symm
      complete := by
        intro J s d g
        rw [Ultrafilter.mem_map,preimage_iInter]
        exact m.complete s _ fun j => Ultrafilter.mem_map.mp (g j) }
  refine ⟨⟨M,?_⟩⟩
  intro g
  by_cases a : R (g ∘ f) f
  · obtain ⟨x,h⟩ := c a
    exact ⟨x,Ultrafilter.mem_map.mpr (m.upward h (fun _ e _ => e))⟩
  let z : Index κ := ToType.mk ⟨0,ord_pos.mpr (aleph0_pos.trans m.uncountable)⟩
  exact ⟨z,Ultrafilter.mem_map.mpr (m.upward (Ultrafilter.compl_mem_iff_notMem.mpr a)
    fun _ t u => (t u).elim)⟩

namespace Normal
variable (m : Normal κ)

theorem small {X : Type} (l : #X < κ) (f : Index κ → X) :
    ∃ x, {i | f i = x} ∈ m.U := by
  obtain ⟨i,h⟩ := m.inhabited (m.homogeneous l fun x => {i | f i = x})
  exact ⟨f i,(h _).mp rfl⟩

def High (J : Type) (η : Index κ) :=
  ∀ f : J → Index κ, ∃ b < η, ∀ j, f j < η → f j < b

theorem high {J : Type} (l : #J < κ) : {η | High J η} ∈ m.U := by
  by_contra a
  let E := {η : Index κ | ¬High J η}
  have e : E ∈ m.U := Ultrafilter.compl_mem_iff_notMem.mpr a
  have bad (η : Index κ) : ∃ f : J → Index κ,
      η ∈ E → ¬∃ b < η, ∀ j, f j < η → f j < b := by
    by_cases k : η ∈ E
    · obtain ⟨f,n⟩ := not_forall.mp (show ¬High J η from k)
      exact ⟨f,fun _ => n⟩
    exact ⟨fun _ => η,fun m => (k m).elim⟩
  choose f h using bad
  choose x v using fun j => m.regress (fun η => f η j)
  have cf : κ ≤ Order.cof (Index κ) := m.regular.trans_eq (cof_toType _).symm
  obtain ⟨b,w⟩ := Moore.Game.strict_bound (l.trans_le cf) x
  obtain ⟨η,g,y,z⟩ := m.inhabited (m.meet e (m.meet (m.tail b)
    (m.complete l (fun j => {η | f η j < η → f η j = x j}) v)))
  exact h η g ⟨b,y,fun j s => (mem_iInter.mp z j s).trans_lt (w j)⟩

theorem diagonal {X : Type} (c : Countable X) (s : X → Set (Index κ))
    (h : ∀ x, s x ∈ m.U) : (⋂ x, s x) ∈ m.U :=
  m.complete ((mk_le_aleph0_iff.mpr c).trans_lt m.uncountable) s h

end Normal

end
end PaperII.CHFirst
