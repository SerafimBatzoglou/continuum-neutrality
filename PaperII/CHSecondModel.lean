import PaperII.CHSecondLift

/-! # A single Skolem rule for mixed finite-word stages -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

open Moore.Iteration.Skolem
def decide (c : Mix.Coding T.system E) (x : P × Option E) : Set P :=
  {p | ¬Compatible p x.1 ∨ ∃ a : Node T, a.base = p ∧ c.order.le (pack c a) x}

theorem decide_dense (c : Mix.Coding T.system E) (x : P × Option E) :
    Prefix.Dense (decide c x) := by
  intro p
  by_cases h : Compatible p x.1
  · obtain ⟨r,l,k⟩ := h
    obtain ⟨q,d,s,v,m⟩ := Task.pairs c (r,x.2)
    exact ⟨q,d.trans l,.inr ⟨⟨q,s,v⟩,rfl,c.order.le_trans _ _ _ m (c.law.same k _)⟩⟩
  exact ⟨p,le_rfl,.inl h⟩

inductive Tag (c : Mix.Coding T.system E) where
| lvl : I → Tag c
| pre : P → Tag c
| part : Part → Tag c
| pair : Node T → Tag c
| name : P × Option E → Tag c
| request : Set P → Tag c
| task : Set (P × Option E) → Tag c

open Tag (lvl pre pair name request task)

def Query (c : Mix.Coding T.system E) (a : Node T) (β : I) (E : Set (P × Option E)) (p : P) (ν : I)
    (u : Pattern) (b : Node T) :=
  Goal a β (preimage c E) u b ∧ p ≤ b.base ∧ b.data.top < ν

def answers (c : Mix.Coding T.system E) (a : Node T) (β : I) (E : Set (P × Option E)) (p : P) (ν : I) : Outputs (Tag c) :=
  ⟨⋃ u ∈ smallPatterns ν, (pickOne pair (Query c a β E p ν u)).val,
    (count_patterns ν).biUnion fun _ _ => (pickOne _ _).property⟩

def rule (c : Mix.Coding T.system E) : Rule (Tag c)
  | [] => ⟨{Tag.part zeroPart,task Set.univ},by simp⟩
  | [.lvl i] => ⟨lvl '' Iio (Tower.next (Tower.next i)),
      (Branches.initial_countable _).image _⟩
  | [.part s] => singleton (lvl s.top)
  | [.pair a] => ⟨{pre a.base,Tag.part a.data,name (pack c a)},by simp⟩
  | [.name x] => ⟨{pre x.1,request (decide c x)},by simp⟩
  | [.pre p,.part s] => pickOne pair (fun a => a.base = p ∧ a.data = s)
  | [.pre p,.name x] => pickOne pair (fun a => a.base = p ∧ c.order.le (pack c a) x)
  | [.pair a,.task E] => pickOne name (fun x => x ∈ E ∧ c.order.le (pack c a) x)
  | [.pair a,.lvl β,.task E] => singleton (request {p | demand a β (preimage c E) p})
  | [.pair a,.lvl β,.task E,.pre p] => pickOne lvl (Bounded a β (preimage c E) p)
  | [.pair a,.lvl β,.task E,.pre p,.lvl ν] => answers c a β E p ν
  | _ => ⟨∅,countable_empty⟩

structure ModelOf (c : Mix.Coding T.system E) where
  mem : Set (Tag c)
  count : mem.Countable
  closed : Closed (rule c) mem

namespace ModelOf
variable {c : Mix.Coding T.system E} (M : ModelOf c)
theorem blank : Tag.part zeroPart ∈ M.mem :=
  M.closed [] (by simp) (mem_insert _ _)

theorem tasks : task Set.univ ∈ M.mem :=
  M.closed [] (by simp) (Or.inr (mem_singleton _))

theorem top_known {s} (h : Tag.part s ∈ M.mem) : lvl s.top ∈ M.mem :=
  M.closed [Tag.part s] (by simpa using h) (mem_singleton _)

theorem cut : ∃ δ, AtLimit δ ∧ ∀ i, lvl i ∈ M.mem ↔ i < δ := by
  have inj : Function.Injective (lvl (c := c)) := fun _ _ e => Tag.lvl.inj e
  obtain ⟨b,hb⟩ := Reading.bound (M.count.preimage inj)
  obtain ⟨δ,hd,least⟩ := wellFounded_lt.has_min {i | lvl i ∉ M.mem}
    ⟨b,fun m => lt_irrefl _ (hb _ m)⟩
  have init (i j) (m : lvl i ∈ M.mem) (l : j ≤ Tower.next i) : lvl j ∈ M.mem :=
    M.closed [lvl i] (by simpa using m) ⟨j,l.trans_lt (Tower.next_high _),rfl⟩
  have e (i) : lvl i ∈ M.mem ↔ i < δ :=
    ⟨fun x => lt_of_not_ge fun l => hd (init i δ x (l.trans (Tower.next_high _).le)),
      fun l => by_contra fun a => least i a l⟩
  exact ⟨δ,Check.limit_iff.mp ⟨⟨_,(e _).mp (M.top_known M.blank)⟩,
    fun i l => ⟨_,Tower.next_high i,(e _).mp (init i _ ((e _).mpr l) le_rfl)⟩⟩,e⟩

def height := M.cut.choose
theorem limit : AtLimit M.height := M.cut.choose_spec.1
theorem level (i) : lvl i ∈ M.mem ↔ i < M.height := M.cut.choose_spec.2 i

def bases := pre ⁻¹' M.mem
def parts := Tag.part ⁻¹' M.mem
def demands := request ⁻¹' M.mem
def names := name ⁻¹' M.mem
def asks := {E | task E ∈ M.mem ∧ @Prefix.Dense _ c.order E}

theorem small : M.bases.Countable :=
  M.count.preimage (show Function.Injective (pre (c := c)) from fun _ _ e => Tag.pre.inj e)

theorem listing : ∃ E : ℕ → Set (P × Option E), M.asks = range E := by
  have inj : Function.Injective (task (c := c)) := fun _ _ e => Tag.task.inj e
  have sm : M.asks.Countable := (M.count.preimage inj).mono fun _ h => h.1
  exact sm.exists_eq_range ⟨Set.univ,M.tasks,fun p => ⟨p,c.order.le_refl _,mem_univ _⟩⟩

def denseSet := M.listing.choose
theorem listed (n) : M.denseSet n ∈ M.asks := M.listing.choose_spec.symm ▸ mem_range_self _

theorem sees {x : Node T} (m : Knows M.bases M.parts x) : pair x ∈ M.mem := by
  obtain ⟨u,k,a,b⟩ := pickedOne (pair (c := c)) (fun y => y.base = x.base ∧ y.data = x.data)
    ⟨x,rfl,rfl⟩
  have eq : u = x := by cases u; cases x; simp_all
  rw [← eq]
  exact M.closed [pre x.base,Tag.part x.data] (by simp; exact m) k

theorem knows {x : Node T} (k : pair x ∈ M.mem) : Knows M.bases M.parts x :=
  ⟨M.closed [pair x] (by simpa using k) (mem_insert _ _),
    M.closed [pair x] (by simpa using k) (Or.inr (mem_insert _ _))⟩

theorem packed {x : Node T} (k : pair x ∈ M.mem) : pack c x ∈ M.names :=
  M.closed [pair x] (by simpa using k) (Or.inr (Or.inr (mem_singleton _)))

def inside : Inside T M.height where
  bases := M.bases
  small := M.small
  parts := M.parts
  low _ h := (M.level _).mp (M.top_known h)
  demands := M.demands
  dense n := preimage c (M.denseSet n)
  asks n := dense_preimage c (M.listed n).2
  request := by
    intro a h n β l
    exact M.closed [pair a,lvl β,task (M.denseSet n)]
      (by simp [M.sees h,M.level,l,(M.listed n).1]) (mem_singleton _)
  bound := by
    intro a h n β l p m u
    obtain ⟨ν,e,v⟩ := pickedOne (lvl (c := c)) _ u
    have pm : pre p ∈ M.mem := m
    exact ⟨ν,(M.level _).mp (M.closed [pair a,lvl β,task (M.denseSet n),pre p]
      (by simp [M.sees h,M.level,l,(M.listed n).1,pm]) e),v⟩
  witness := by
    intro a h n β l p m ν k u lo y
    obtain ⟨b,e,v⟩ := pickedOne pair (Query c a β (M.denseSet n) p ν u) y
    have pm : pre p ∈ M.mem := m
    exact ⟨b,M.knows (M.closed [pair a,lvl β,task (M.denseSet n),pre p,lvl ν]
      (by simp [M.sees h,M.level,l,(M.listed n).1,pm,k])
      (mem_biUnion (show u ∈ smallPatterns ν from lo) e)),v⟩


end ModelOf

end
end PaperII.CHSecond
