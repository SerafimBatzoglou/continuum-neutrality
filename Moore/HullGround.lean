import Moore.HullClosure
import Moore.HullFrame

/-!
# A fixed system of Skolem operations for the trace iteration

Only the objects of the frame are coded inside the ambient levels.
Other sorts, in particular ground dense families, have separate tags.
This avoids any assumption that the whole powerset of an iteration
can be coded at one of its small levels.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B]

inductive Tag (A : Type u) (L : Type v) (U : Type)
  | raw : A → Tag A L U
  | level : O → Tag A L U
  | node : Small A → Tag A L U
  | gen : Gen A → Tag A L U
  | plan : Plan A L → Tag A L U
  | dense : DenseFamily A L U → Tag A L U
  | factor : U → Tag A L U

open Tag
variable {U : Type} {F : Language A L W B}

def objects (S : Set (Tag A L U)) : Set A := raw ⁻¹' S

theorem objects_countable {S : Set (Tag A L U)} (h : S.Countable) : (objects S).Countable :=
  h.preimage (by intro x y e; exact Tag.raw.inj e)

/-- The nonblank support and the objects occurring in decorations
are finite for any plan good at any stage. -/
def parts (F : Language A L W B) (p : Plan A L) : Set A :=
  (F.name ∘ Gen.body) '' (p.gens : Set (Gen A)) ∪
  (F.obj ∘ Gen.top) '' (p.gens : Set (Gen A)) ∪
  F.obj '' {i | p.data (Order.succ i) ≠ blank} ∪
  ⋃ k ∈ {k | p.data k ≠ blank}, Prod.snd '' (p.data k).dec

theorem parts_finite {p : Plan A L} {α : O} (hp : Good F α p) : (parts F p).Finite := by
  obtain ⟨s,_,off⟩ := hp.data
  have fin : {k | p.data k ≠ blank}.Finite :=
    s.finite_toSet.subset (fun k h => by_contra (fun no => h (off k no)))
  have pred : {i | p.data (Order.succ i) ≠ blank}.Finite :=
    fin.preimage Order.succ_injective.injOn
  exact (((p.gens.finite_toSet.image _).union (p.gens.finite_toSet.image _)).union
    (pred.image _)).union (fin.biUnion (fun k _ => (p.data k).finiteDec.image Prod.snd))

def unpacked (F : Language A L W B) (p : Plan A L) : Outputs (Tag A L U) :=
  if h : ∃ α, Good F α p then
    ⟨raw '' parts F p,(parts_finite (Classical.choose_spec h)).countable.image _⟩
  else ⟨∅,countable_empty⟩

def earlier (k : O) : Set O := {a | a < k ∧ k < μ.ord}

theorem earlier_countable (k : O) : (earlier k).Countable := by
  by_cases h : k < μ.ord
  · exact (countable_initial h).mono (fun _ ha => ha.1)
  exact countable_empty.mono (fun _ ha => (h ha.2).elim)

variable [Preorder U]

def zeroChoices (C : AntichainChoice U) (D : DenseFamily A L U) : Outputs (Tag A L U) :=
  let t := C.pick {u | D (bare ∅) u}
  if h : t.Countable then ⟨factor '' t,h.image _⟩ else ⟨∅,countable_empty⟩

/-- All choices for existential reflection at a limit, and for
the product antichains at stage zero, are fixed before the hull.
The list arguments encode the arity and the sorts. -/
def rules (G : Geometry F) (C : AntichainChoice U) : Rule (Tag A L U)
  | [] => ⟨{raw (F.obj 0),raw (F.obj μ.ord),plan (bare ∅)},by simp⟩
  | [raw a] => ⟨level '' (F.obj ⁻¹' {a}) ∪
      node '' ((fun x : Small A => F.name x.val) ⁻¹' {a}),
      (((countable_singleton a).preimage F.ord_inj).image _).union
        (((countable_singleton a).preimage G.coding).image _)⟩
  | [level k] => ⟨{raw (F.obj (Order.succ k))} ∪
      (raw ∘ F.obj) '' (Order.succ ⁻¹' {k}) ∪
      (raw ∘ F.obj) '' earlier k ∪ range (fun i => raw (F.obj (G.cut k i).ord)),
      (((countable_singleton _).union
        (((countable_singleton k).preimage Order.succ_injective).image _)).union
        ((earlier_countable k).image _)).union (countable_range _)⟩
  | [node x] => ⟨raw '' x.val ∪
      {raw (F.name (F.obj '' {k | F.active x.val k})),raw (F.obj (F.height x.val))},
      (x.property.image _).union (by simp)⟩
  | [level k,node x] => ⟨{raw (F.name (F.proj x.val k))} ∪
      range (fun i => raw (F.obj (F.bound k i (F.proj x.val k)))),
      (countable_singleton _).union (countable_range _)⟩
  | [node x,level k] => ⟨{gen ⟨k,x.val⟩},countable_singleton _⟩
  | [gen g,plan p] => ⟨{plan (bare (insert g p.gens))},countable_singleton _⟩
  | [plan p] => unpacked F p
  | [dense D] => zeroChoices C D
  | [level α,level β,plan e,dense D] =>
      ⟨{dense (Project F α β e D)},countable_singleton _⟩
  | [level α,level β,plan e,dense D,plan p,factor t] =>
      witnesses (fun _ : Unit => Witness F α β e D p t) plan
  | _ => ⟨∅,countable_empty⟩

end
end Moore.Iteration.Skolem
