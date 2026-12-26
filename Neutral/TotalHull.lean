import Neutral.Total
/-! Recover the finite-parameter consequence of ALM total properness
from a single witness to total genericity on countable hulls. -/
namespace Neutral.ListStep.Prefix
open Moore.Iteration.Skolem Set
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P]

def TotalProper (P : Type) [Preorder P] :=
  ∃ (Y : Type) (e : P ↪ Y) (d : Set P → Y) (g : Rule Y),
    ∀ M : Set Y, M.Countable → Closed g M → ∀ p, e p ∈ M →
      ∃ q ≤ p, ∀ D, d D ∈ M → Dense D → ∃ r ∈ D, e r ∈ M ∧ q ≤ r

theorem TotalProper.total (t : TotalProper P) : Total P := by
  obtain ⟨Y,e,z,g,h⟩ := t
  intro X c d inj A a F f p
  let L := Sum.inl (α := X) (β := Y)
  let R := Sum.inr (α := X) (β := Y)
  let move : X ⊕ Y → Set (X ⊕ Y)
    | .inl x => (R ∘ z) '' d ⁻¹' {x}
    | .inr y => (L ∘ c) '' e ⁻¹' {y}
  have small (x) : (move x).Countable := by
    cases x with
    | inl i => exact ((countable_singleton i).preimage inj).image _
    | inr i => exact ((countable_singleton i).preimage e.injective).image _
  let W : Rule (X ⊕ Y) := fun l =>
    let b := l.filterMap Sum.getLeft?
    let u := l.filterMap Sum.getRight?
    ⟨(L '' F b.toFinset ∪ R '' (g u).val) ∪ ⋃ x ∈ {w | w ∈ l}, move x,
      (((f _).image _).union ((g _).property.image _)).union
        (l.finite_toSet.countable.biUnion (fun x _ => small x))⟩
  let S := insert (R (e p)) (L '' A)
  let M := hull W S
  have cm : M.Countable := countable W ((a.image L).insert _)
  have cl : Closed W M := closed_hull W S
  have sub : S ⊆ M := contains W S
  have transfer (x) (m : x ∈ M) : move x ⊆ M := by
    intro y b
    exact cl [x] (by simpa using m) (Or.inr (mem_biUnion (by simp : x ∈ ([x] : List _)) b))
  have left (l : List X) (m : ∀ x ∈ l, L x ∈ M) : L '' F l.toFinset ⊆ M := by
    have a : (l.map L).filterMap Sum.getLeft? = l := by simp [L,List.filterMap_map,Function.comp_def]
    intro x b
    apply cl (l.map L) (by simpa using m)
    apply Or.inl
    exact Or.inl (by simpa only [a] using b)
  have right : Closed g (R ⁻¹' M) := by
    intro l m y b
    have a : (l.map R).filterMap Sum.getRight? = l := by simp [R,List.filterMap_map,Function.comp_def]
    apply cl (l.map R) (by simpa using m)
    apply Or.inl
    exact Or.inr (mem_image_of_mem R (by simpa only [a] using b))
  obtain ⟨q,k,u⟩ := h _ (cm.preimage Sum.inr_injective) right p (sub (mem_insert _ _))
  refine ⟨L ⁻¹' M,cm.preimage Sum.inl_injective,
    fun x b => sub (Or.inr (mem_image_of_mem _ b)),?_,q,k,?_⟩
  · intro s b x y
    apply left s.toList (fun i m => b (Finset.mem_toList.mp m))
    exact mem_image_of_mem L (by simpa using y)
  intro D m de
  have dm : R (z D) ∈ M := transfer _ m (mem_image_of_mem (R ∘ z) (show D ∈ d ⁻¹' {d D} from rfl))
  obtain ⟨r,b,j,l⟩ := u D dm de
  exact ⟨r,b,transfer _ j (mem_image_of_mem (L ∘ c) (show r ∈ e ⁻¹' {e r} from rfl)),l⟩
end
end Neutral.ListStep.Prefix
