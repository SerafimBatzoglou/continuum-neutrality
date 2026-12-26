import Neutral.CHCut
import Moore.IterationCC
/-! Countable support with stage-dependent alphabets at a large
regular cardinal. Blank letters are the weakest conditions. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open scoped Classical
noncomputable section
abbrev K := Cardinal.{0}
abbrev Stage (θ : K) := Index θ
abbrev Book (θ : K) := Stage θ → Type
variable {θ : K}

abbrev Letter (L : Book θ) (i : Stage θ) := Option (L i)
variable {L : Book θ}
def used (f : ∀ i, Letter L i) := {i | f i ≠ none}

@[ext] structure Plan (L : Book θ) (A : Set (Stage θ)) where
  val : ∀ i, Letter L i
  small : (used val).Countable
  within : used val ⊆ A

abbrev Past (L : Book θ) (i : Stage θ) := Plan L (Iio i)
abbrev Next (L : Book θ) (i : Stage θ) := Past L i × Letter L i
abbrev Whole (L : Book θ) := Plan L Set.univ

namespace Plan
variable {A B : Set (Stage θ)} {i j : Stage θ}

def blank (L : Book θ) (A : Set (Stage θ)) : Plan L A where
  val _ := none
  small := by simp [used]
  within := by simp [used]

instance (A : Set (Stage θ)) : Nonempty (Plan L A) := ⟨blank L A⟩

theorem off (p : Plan L A) (l : i ∉ A) : p.val i = none := by
  by_contra e
  exact l (p.within e)

def cut (p : Plan L A) (i : Stage θ) : Past L i where
  val j := if j < i then p.val j else none
  small := p.small.mono fun j h => by
    change (if j < i then p.val j else none) ≠ none at h
    split at h
    · exact h
    contradiction
  within := by
    intro j h
    by_contra l
    exact h (ite_eq_right (show ¬ j < i from l))

def send (p : Plan L A) : (Whole L) := ⟨p.val,p.small,subset_univ _⟩
def view (p : Plan L A) (i : Stage θ) : Next L i := (p.cut i,p.val i)

theorem nested (p : Plan L A) (l : j ≤ i) : (p.cut i).cut j = p.cut j := by
  apply Plan.ext; funext k
  by_cases h : k < j
  · simp [cut,h,h.trans_le l]
  simp [cut,h]

theorem earlier (p : Plan L A) (l : j < i) : (p.cut i).view j = p.view j :=
  Prod.ext (nested p l.le) (ite_eq_left l)

theorem sameCut (p : Plan L A) (l : used p.val ⊆ Iio i) : (p.cut i).send = p.send := by
  apply Plan.ext; funext j
  by_cases v : j < i
  · exact ite_eq_left v
  have e : p.val j = none := by by_contra e; exact v (l e)
  exact (ite_eq_right v).trans e.symm

theorem restore (p : Past L i) : p.send.cut i = p := by
  apply Plan.ext; funext j
  by_cases h : j < i
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (p.off h).symm

def splice (p : (Whole L)) (x : Next L i) : (Whole L) where
  val k := if k < i then x.1.val k else if h : k = i then h.symm ▸ x.2 else p.val k
  small := by
    apply ((x.1.small.union p.small).insert i).mono
    intro k e
    by_cases l : k < i
    · exact .inr (.inl (fun z => e ((ite_eq_left l).trans z)))
    by_cases h : k = i
    · exact .inl h
    exact .inr (.inr fun z => e ((ite_eq_right l).trans ((dite_eq_right h).trans z)))
  within := subset_univ _

theorem at_splice (p : (Whole L)) (x : Next L i) : (p.splice x).view i = x := by
  apply Prod.ext
  · apply Plan.ext; funext k
    by_cases l : k < i
    · simp [view,cut,splice,l]
    simp [view,cut,splice,l,x.1.off l]
  simp [view,splice]

theorem before_splice (p : (Whole L)) (x : Next L i) (l : j < i) :
    (p.splice x).view j = x.1.view j := by
  rw [← earlier (p.splice x) l]
  exact congrArg (fun y : Next L i => y.1.view j) (p.at_splice x)

theorem after_splice (p : (Whole L)) (x : Next L i) (l : i < j) :
    (p.splice x).val j = p.val j := by simp [splice,not_lt.mpr l.le,l.ne']

end Plan
end
end Neutral.Long
