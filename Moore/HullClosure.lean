import Moore.IterationCardinals

/-!
# Countable closure for many-sorted forcing parameters

A rule returns countably many objects for any finite list of
parameters. The rule is fixed before taking a hull. Additional
parameters and operations can be included without changing that rule.
-/

namespace Moore.Iteration.Skolem

open Set
noncomputable section
universe u v
variable {T : Type u}

abbrev Outputs (T : Type u) := {s : Set T // s.Countable}
abbrev Rule (T : Type u) := List T → Outputs T

def together (g h : Rule T) : Rule T :=
  fun l => ⟨(g l).val ∪ (h l).val,(g l).property.union (h l).property⟩

def Closed (g : Rule T) (S : Set T) : Prop :=
  ∀ l, (∀ x ∈ l, x ∈ S) → (g l).val ⊆ S

theorem closed_union {g h : Rule T} {S : Set T} :
    Closed (together g h) S ↔ Closed g S ∧ Closed h S :=
  ⟨fun c => ⟨fun l hl _ h => c l hl (Or.inl h),fun l hl _ h => c l hl (Or.inr h)⟩,
   fun ⟨a,b⟩ l hl => union_subset (a l hl) (b l hl)⟩

def advance (g : Rule T) (s : Set T) : Set T :=
  s ∪ ⋃ l : List s, (g (l.map Subtype.val)).val

theorem advance_countable (g : Rule T) {s : Set T} (hs : s.Countable) :
    (advance g s).Countable := by
  have : Countable s := hs.to_subtype
  exact hs.union (countable_iUnion fun l => (g (l.map Subtype.val)).property)

theorem added (g : Rule T) {s : Set T} {l : List T} (h : ∀ x ∈ l, x ∈ s) :
    (g l).val ⊆ advance g s := by
  let t : List s := l.attach.map (fun x => ⟨x.val,h _ x.property⟩)
  have eq : t.map Subtype.val = l := by simp [t, Function.comp_def]
  intro x hx
  refine Or.inr (mem_iUnion.mpr ⟨t,?_⟩)
  rwa [eq]

def stage (g : Rule T) (s : Set T) : ℕ → Set T
  | 0 => s
  | n+1 => advance g (stage g s n)

theorem stage_mono (g : Rule T) (s : Set T) : Monotone (stage g s) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

def hull (g : Rule T) (s : Set T) : Set T := ⋃ n, stage g s n

theorem contains (g : Rule T) (s : Set T) : s ⊆ hull g s :=
  subset_iUnion (stage g s) 0

theorem countable (g : Rule T) {s : Set T} (hs : s.Countable) :
    (hull g s).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact hs
  | succ _ ih => exact advance_countable g ih

theorem finite_stage (g : Rule T) (s : Set T) (l : List T) (h : ∀ x ∈ l, x ∈ hull g s) :
    ∃ n, ∀ x ∈ l, x ∈ stage g s n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (h x (by simp))
    obtain ⟨m,hm⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨max n m,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|h
    · exact stage_mono g s (le_max_left ..) hn
    exact stage_mono g s (le_max_right ..) (hm _ h)

theorem closed_hull (g : Rule T) (s : Set T) : Closed g (hull g s) := by
  intro l hl x hx
  obtain ⟨n,hn⟩ := finite_stage g s l hl
  exact mem_iUnion.mpr ⟨n+1,added g hn hx⟩

/-- Countably many existential queries, with one fixed choice for each
satisfiable query. -/
def witnesses {J : Type v} [Countable J] {X : Type*} (φ : J → X → Prop)
    (tag : X → T) : Outputs T :=
  ⟨range (fun j : {j // ∃ x, φ j x} => tag (Classical.choose j.property)),countable_range _⟩

theorem witness {J : Type v} [Countable J] {X : Type*} {φ : J → X → Prop}
    {tag : X → T} {S : Set T} (h : (witnesses φ tag).val ⊆ S)
    {j : J} (yes : ∃ x, φ j x) : ∃ x, tag x ∈ S ∧ φ j x :=
  ⟨_,h ⟨⟨j,yes⟩,rfl⟩,Classical.choose_spec yes⟩

end
end Moore.Iteration.Skolem
