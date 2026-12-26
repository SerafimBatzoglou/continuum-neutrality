import Moore.HullRich

/-!
# Recovering the ambient hull

A countable language on a larger structure may use objects of sorts
that have no tag in the forcing presentation. The induced operations
on finite lists of tags recover the *exact* trace of an ambient hull
on the tagged sorts. This permits the successor implication to be
stated for ambient hulls with all the auxiliary sorts present.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set
open scoped Classical
noncomputable section

variable {T E : Type*}

theorem hull_le {g : Rule T} {s t : Set T} (c : Closed g t) (sub : s ⊆ t) :
    hull g s ⊆ t := by
  apply iUnion_subset
  intro n
  induction n with
  | zero => exact sub
  | succ n ih =>
    apply union_subset ih
    apply iUnion_subset
    intro l
    apply c
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact ih a.property

theorem hull_mono (g : Rule T) {s t : Set T} (sub : s ⊆ t) : hull g s ⊆ hull g t :=
  hull_le (closed_hull g t) (sub.trans (contains g t))

variable (g : Rule E) (enc : T ↪ E)

def seed (l : List T) : Set E := enc '' {a | a ∈ l}

def induced : Rule T :=
  fun l => ⟨enc ⁻¹' (hull g (seed enc l)),
    (countable g ((l.finite_toSet.countable).image _)).preimage enc.injective⟩

def Generated (S : Set T) (x : E) : Prop :=
  ∃ l, (∀ a ∈ l, a ∈ S) ∧ x ∈ hull g (seed enc l)

theorem finite_arguments {S : Set T} {b : List E} (h : ∀ x ∈ b, Generated g enc S x) :
    ∃ l, (∀ a ∈ l, a ∈ S) ∧ ∀ x ∈ b, x ∈ hull g (seed enc l) := by
  induction b with
  | nil => exact ⟨[],by simp⟩
  | cons x b ih =>
    obtain ⟨l,hl,xl⟩ := h x (by simp)
    obtain ⟨r,hr,t⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨l ++ r,fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a),fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|mem
    · exact hull_mono g (image_mono (fun _ hm => List.mem_append.mpr (Or.inl hm))) xl
    exact hull_mono g (image_mono (fun _ hm => List.mem_append.mpr (Or.inr hm))) (t y mem)

/-- Every countable set closed under the induced operations is exactly
the pullback of a countable closed ambient set. -/
theorem ambient {S : Set T} (cnt : S.Countable) (c : Closed (induced g enc) S) :
    ∃ M, M.Countable ∧ Closed g M ∧ enc ⁻¹' M = S := by
  let M := hull g (enc '' S)
  have finite : M ⊆ {x | Generated g enc S x} := by
    apply hull_le
    · intro b hb x hx
      obtain ⟨l,hl,all⟩ := finite_arguments g enc hb
      exact ⟨l,hl,closed_hull g _ b all hx⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨[a],by simp [ha],contains g _ ⟨a,by simp,rfl⟩⟩
  refine ⟨M,countable g (cnt.image _),closed_hull g _,Subset.antisymm ?_
    (fun a ha => contains g _ ⟨a,ha,rfl⟩)⟩
  intro a ha
  obtain ⟨l,hl,xl⟩ := finite ha
  exact c l hl xl

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {G : Geometry F} {C : AntichainChoice U}
  {α : O}

def AmbientStep (G : Geometry F) (C : AntichainChoice U) (α : O)
    (g : Rule E) (code : Tag A L U ↪ E) : Prop :=
  ∀ M, M.Countable → Closed g M →
    ∀ h : Standard G C (code ⁻¹' M), F.obj α ∈ objects (code ⁻¹' M) →
    ∀ i < α, F.obj i ∈ objects (code ⁻¹' M) →
      Master F h.elementary i → Master F h.elementary (Order.succ i)

theorem AmbientStep.induction {g : Rule E} {code : Tag A L U ↪ E}
    (step : AmbientStep G C α g code) : Successors G C (induced g code) α := by
  intro S h aux
  obtain ⟨M,cnt,closed,rfl⟩ := ambient g code h.count aux
  exact step M cnt closed h

end
end Moore.Iteration.Skolem
