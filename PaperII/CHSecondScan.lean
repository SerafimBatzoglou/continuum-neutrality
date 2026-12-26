import PaperII.CHSecondSparse
import PaperII.CHSecondHull
import Neutral.Widths

/-! # Skolem rules identifying the filtration traces of the models -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

namespace Request
open Moore.Iteration.Skolem
variable (R : Request P) {A : Address} {tot : Total P}

/-- Every fixed countable row is determined by its condition and index. -/
def visible (A : Address) (q : P) (i : I) : Set A.c.ToType :=
  insert A.middle (insert A.first (insert A.second (insert (A.idAt i)
    (if h : ∃ S : Set A.c.ToType, S.Countable ∧ Fixed R.data q i S then h.choose else ∅))))

theorem visible_count (A : Address) (q : P) (i : I) : (R.visible A q i).Countable := by
  unfold visible
  repeat apply Set.Countable.insert
  split
  · next h => exact h.choose_spec.1
  exact countable_empty

theorem visible_fixed {S : Set A.c.ToType} (k : S.Countable) (h : Fixed R.data q i S) :
    S ⊆ R.visible A q i := by
  have y : ∃ S : Set A.c.ToType, S.Countable ∧ Fixed R.data q i S := ⟨S,k,h⟩
  intro x m
  unfold visible
  rw [dite_eq_left y]
  exact .inr (.inr (.inr (.inr ((y.choose_spec.2 x q le_rfl).mp ((h x q le_rfl).mpr m)))))

variable (c : Mix.Coding (R.task tot).system E)
open Tag (pre lvl)

def atAddress (p : P) (f : Address → Outputs (Tag c)) : Outputs (Tag c) :=
  if h : ∃ A, R.on p A then f h.choose else ⟨∅,countable_empty⟩

theorem included (p : P) (f : Address → Outputs (Tag c)) (h : R.on p A) :
    (f A).val ⊆ (R.atAddress c p f).val := by
  have k : ∃ A, R.on p A := ⟨A,h⟩
  rw [atAddress,dite_eq_left k,R.unique k.choose_spec h]

def rowsHit (A : Address) (q : P) (i : I) : Outputs (Tag c) :=
  ⟨(Tag.request ∘ R.hit A) '' R.visible A q i,(R.visible_count A q i).image _⟩

def indices (A : Address) (q : P) (i : I) (r : P) : Outputs (Tag c) :=
  ⟨⋃ x ∈ R.visible A q i, (pickOne lvl (fun j => (member R.data j x).atCond r)).val,
    (R.visible_count A q i).biUnion fun _ _ => (pickOne _ _).property⟩

def scan : Rule (Tag c)
  | [] => singleton (Tag.request R.decideInput)
  | [.lvl δ] => singleton (Tag.request (Decides R.N δ))
  | [.pre p,.lvl i] => R.atAddress c p (fun A => singleton (Tag.request (R.list A i)))
  | [.pre p,.pre q,.lvl i] => R.atAddress c p (fun A => R.rowsHit c A q i)
  | [.pre p,.pre q,.lvl i,.pre r] => R.atAddress c p (fun A => R.indices c A q i r)
  | _ => ⟨∅,countable_empty⟩
variable {R c} (M : ModelOf c)

def seen (A : Address) : Set A.c.ToType :=
  ⋃ q ∈ M.bases, ⋃ i ∈ Iio M.height, R.visible A q i

theorem sees (a : q ∈ M.bases) (l : i < M.height) :
    R.visible A q i ⊆ seen M A :=
  fun _ h => mem_biUnion a (mem_biUnion (mem_Iio.mpr l) h)

theorem slice (h : Closed (R.scan c) M.mem) (m : p ∈ M.bases) (k : R.on p A) :
    R.Slice A M.bases M.height (seen M A) := by
  refine ⟨M.limit,M.small.biUnion fun q _ =>
    (Branches.initial_countable _).biUnion fun i _ => R.visible_count _ q i,?_,?_⟩
  · intro x u r v g
    obtain ⟨q,mq,z⟩ := mem_iUnion₂.mp u
    obtain ⟨i,l,e⟩ := mem_iUnion₂.mp z
    obtain ⟨j,b,a⟩ := pickedOne (lvl (c := c)) _ g
    have a₀ : pre p ∈ M.mem := m
    have a₁ : pre q ∈ M.mem := mq
    have a₂ : pre r ∈ M.mem := v
    exact ⟨j,(M.level _).mp (h [pre p,pre q,lvl i,pre r]
      (by simp [a₀,a₁,a₂,M.level,mem_Iio.mp l])
      (R.included c p (fun A => R.indices c A q i r) k (mem_biUnion e b))),a⟩
  intro i l q a Y b g
  exact (R.visible_fixed b g).trans (sees M a l)

theorem agrees (h : Closed (R.scan c) M.mem) (m : p ∈ M.bases) (k : R.on p A)
    (g : Stages.MasterAt M q) : R.Matches A M.bases M.height (seen M A) q := by
  have a₀ : pre p ∈ M.mem := m
  constructor
  · intro x u
    obtain ⟨r,mr,z⟩ := mem_iUnion₂.mp u
    obtain ⟨i,l,e⟩ := mem_iUnion₂.mp z
    have a₁ : pre r ∈ M.mem := mr
    exact g _ (h [pre p,pre r,lvl i] (by simp [a₀,a₁,M.level,mem_Iio.mp l])
      (R.included c p (fun A => R.rowsHit c A r i) k (mem_image_of_mem _ e))) (R.hit_dense A x)
  intro i l
  exact g _ (h [pre p,lvl i] (by simp [a₀,M.level,l])
    (R.included c p (fun A => singleton (Tag.request (R.list A i))) k
      (mem_singleton _))) (R.list_dense tot A i)

end Request

end Filter

end
end PaperII.CHSecond
