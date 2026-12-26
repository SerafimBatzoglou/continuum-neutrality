import Neutral.PartName
import Neutral.TotalHull
/-! One countable-valued Skolem rule on the relevant sorts of a
two-step iteration. All choices are made before the model or filter. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Moore.Iteration.Skolem Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P}

inductive Item (N : Input P) where
| lvl : I → Item N
| pre : P → Item N
| part : Part → Item N
| pair : Pair N → Item N
| name : Full N → Item N
| request : Set P → Item N
| task : Set (Full N) → Item N

open Item (lvl pre pair name request task)

def zeroPart := part (Check.index 0) (fun _ => piece (fun _ => false) 0)

def singleton {X : Type} (x : X) : Outputs X :=
  ⟨{x},countable_singleton x⟩

def pickOne {X Y : Type} (f : X → Y) (A : X → Prop) : Outputs Y :=
  if h : ∃ x, A x then singleton (f h.choose) else ⟨∅,countable_empty⟩

theorem pickedOne {X Y : Type} (f : X → Y) (A : X → Prop) (b : ∃ x, A x) :
    ∃ x, f x ∈ (pickOne f A).val ∧ A x := by
  rw [pickOne,dite_eq_left b]
  exact ⟨_,mem_singleton _,b.choose_spec⟩

def Query (a : Pair N) (β : I) (E : Set (Full N)) (p : P) (ν : I)
    (u : Pattern) (b : Pair N) :=
  Goal a β (preimage E) u b ∧ p ≤ b.base ∧ b.data.top < ν

def smallPatterns (ν : I) := {u : Pattern | ∀ x ∈ u, x.1 < ν}

theorem count_patterns (ν : I) : (smallPatterns ν).Countable := by
  let S := Iio ν ×ˢ (univ : Set Piece)
  have sm : S.Countable := (Branches.initial_countable _).prod countable_univ
  have : Countable S := sm.to_subtype
  apply (countable_range fun u : Finset S => u.image Subtype.val).mono
  intro u m
  let f : (↥u) → S := fun x => ⟨x.val,m x.val x.property,mem_univ _⟩
  refine ⟨u.attach.image f,?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact y.property
  · exact fun h => ⟨_,⟨⟨x,h⟩,Finset.mem_attach ..,rfl⟩,rfl⟩

def answers (a : Pair N) (β : I) (E : Set (Full N)) (p : P) (ν : I) : Outputs (Item N) :=
  ⟨⋃ u ∈ smallPatterns ν, (pickOne pair (Query a β E p ν u)).val,
    (count_patterns ν).biUnion fun _ _ => (pickOne _ _).property⟩

def rule (N : Input P) : Rule (Item N)
  | [] => ⟨{Item.part zeroPart,task Set.univ},by simp⟩
  | [.lvl i,.lvl _] => singleton (request (Decides N i))
  | [.lvl i] => ⟨lvl '' Iio (Tower.next (Tower.next i)),
      (Branches.initial_countable _).image _⟩
  | [.part s] => singleton (lvl s.top)
  | [.pair a] => ⟨{pre a.base,Item.part a.data,name (pack a)},by simp⟩
  | [.name x] => ⟨{pre x.base,request (decideName x)},by simp⟩
  | [.pre p,.part s] => pickOne pair (fun a => a.base = p ∧ a.data = s)
  | [.pre p,.name x] => pickOne pair (fun a => a.base = p ∧ pack a ≤ x)
  | [.pair a,.task E] => pickOne name (fun x => x ∈ E ∧ pack a ≤ x)
  | [.pair a,.lvl β,.task E] => singleton (request {p | demand a β (preimage E) p})
  | [.pair a,.lvl β,.task E,.pre p] => pickOne lvl (Bounded a β (preimage E) p)
  | [.pair a,.lvl β,.task E,.pre p,.lvl ν] => answers a β E p ν
  | _ => ⟨∅,countable_empty⟩

structure ModelOf (N : Input P) where
  mem : Set (Item N)
  count : mem.Countable
  closed : Closed (rule N) mem
end
end Neutral.ListStep.Prefix
