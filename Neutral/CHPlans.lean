import Neutral.CHCut
/-! Countable support plans. All codes are chosen over the fixed
alphabet ω₂. The empty coordinate denotes the weakest choice. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section

abbrev Letter := Option Stage
def used (f : Stage → Letter) := {i | f i ≠ none}

@[ext] structure Plan (A : Set Stage) where
  val : Stage → Letter
  small : (used val).Countable
  within : used val ⊆ A

abbrev Past (i : Stage) := Plan (Iio i)
abbrev Next (i : Stage) := Past i × Letter
abbrev Whole := Plan univ

namespace Plan
variable {A B : Set Stage} {i j : Stage}

def blank (A : Set Stage) : Plan A where
  val _ := none
  small := by simp [used]
  within := by simp [used]

instance (A : Set Stage) : Nonempty (Plan A) := ⟨blank A⟩

theorem off (p : Plan A) (l : i ∉ A) : p.val i = none := by
  by_contra e
  exact l (p.within e)

def cut (p : Plan A) (i : Stage) : Past i where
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

def send (p : Plan A) : Whole := ⟨p.val,p.small,subset_univ _⟩
def view (p : Plan A) (i : Stage) : Next i := (p.cut i,p.val i)

theorem nested (p : Plan A) (l : j ≤ i) : (p.cut i).cut j = p.cut j := by
  apply Plan.ext; funext k
  by_cases h : k < j
  · simp [cut,h,h.trans_le l]
  simp [cut,h]

theorem earlier (p : Plan A) (l : j < i) : (p.cut i).view j = p.view j :=
  Prod.ext (nested p l.le) (ite_eq_left l)

theorem sameCut (p : Plan A) (l : used p.val ⊆ Iio i) : (p.cut i).send = p.send := by
  apply Plan.ext; funext j
  by_cases v : j < i
  · exact ite_eq_left v
  have e : p.val j = none := by by_contra e; exact v (l e)
  exact (ite_eq_right v).trans e.symm

theorem restore (p : Past i) : p.send.cut i = p := by
  apply Plan.ext; funext j
  by_cases h : j < i
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (p.off h).symm

def splice (p : Whole) (x : Next i) : Whole where
  val k := if k < i then x.1.val k else if k = i then x.2 else p.val k
  small := by
    apply ((x.1.small.union p.small).insert i).mono
    intro k e
    by_cases l : k < i
    · exact .inr (.inl (fun z => e ((ite_eq_left l).trans z)))
    by_cases h : k = i
    · exact .inl h
    exact .inr (.inr fun z => e ((ite_eq_right l).trans ((ite_eq_right h).trans z)))
  within := subset_univ _

theorem at_splice (p : Whole) (x : Next i) : (p.splice x).view i = x := by
  apply Prod.ext
  · apply Plan.ext; funext k
    by_cases l : k < i
    · simp [view,cut,splice,l]
    simp [view,cut,splice,l,x.1.off l]
  simp [view,splice]

theorem before_splice (p : Whole) (x : Next i) (l : j < i) :
    (p.splice x).view j = x.1.view j := by
  rw [← earlier (p.splice x) l]
  exact congrArg (fun y : Next i => y.1.view j) (p.at_splice x)

theorem after_splice (p : Whole) (x : Next i) (l : i < j) :
    (p.splice x).val j = p.val j := by simp [splice,not_lt.mpr l.le,l.ne']

theorem size (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (A : Set Stage) : #(Plan A) ≤ two := by
  let code (p : Plan A) := (⟨(fun i => (i,p.val i)) '' used p.val,
    (mk_le_aleph0_iff.mpr (p.small.image _).to_subtype).trans_lt
      (aleph0_lt_aleph_one.trans hi)⟩ : {s : Set (Stage × Letter) // #s < two})
  have mem (p : Plan A) k : (k,p.val k) ∈ (code p).val ↔ p.val k ≠ none := by
    simp [code,used]
  have val (p q : Plan A) (e : code p = code q) (k) (v : p.val k ≠ none) :
      p.val k = q.val k := by
    have m := (mem p k).mpr v
    rw [e] at m
    obtain ⟨j,_,f⟩ := m
    obtain ⟨rfl,t⟩ := Prod.mk.inj f
    exact t.symm
  have inj : Function.Injective code := by
    intro p q e
    apply Plan.ext; funext k
    by_cases v : p.val k = none
    · by_cases w : q.val k = none
      · exact v.trans w.symm
      exact (val q p e.symm k w).symm
    exact val p q e k v
  have u := (aleph0_lt_aleph_one.trans hi).le
  have z : #Stage ≤ two := (mk_ord_toType _).le
  exact (mk_le_of_injective inj).trans (Moore.Iteration.bounded_sets u le_rfl (power h)
    (Continuum.Iteration.ListName.prod u z (Continuum.Iteration.ListName.option u z)))

end Plan
end
end Neutral.CH
