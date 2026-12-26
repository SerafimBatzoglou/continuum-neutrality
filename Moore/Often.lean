import Moore.Protection

/-!
# Closure on a club of countable hulls

Any family of requirements depending on finitely supported parameters
can be combined into one ground rule. The support of a parameter does
not need to determine it uniquely. Countably many choices per support
are allowed.
-/
namespace Moore.Iteration.Skolem
open Set Tag
open scoped Classical
noncomputable section

variable {T X : Type*}

def Often (P : Set T → Prop) : Prop :=
  ∃ g : Rule T, ∀ S, S.Countable → Closed g S → P S

namespace Often
variable {P Q : Set T → Prop}

theorem all (h : ∀ S, S.Countable → P S) : Often P :=
  ⟨fun _ => ⟨∅,countable_empty⟩,fun S cnt _ => h S cnt⟩

theorem mono (h : Often P) (le : ∀ S, P S → Q S) : Often Q := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun S cnt c => le S (hg S cnt c)⟩

theorem and (p : Often P) (q : Often Q) : Often fun S => P S ∧ Q S := by
  obtain ⟨g,hg⟩ := p
  obtain ⟨f,hf⟩ := q
  exact ⟨together g f,fun S cnt c =>
    ⟨hg S cnt (closed_union.mp c).1,hf S cnt (closed_union.mp c).2⟩⟩

theorem include_set {t : Set T} (h : t.Countable) : Often fun S => t ⊆ S :=
  ⟨fun _ => ⟨t,h⟩,fun _ _ c => c [] (by simp)⟩

theorem include_one (x : T) : Often fun S => x ∈ S :=
  (include_set (countable_singleton x)).mono fun _ h => h (mem_singleton _)

theorem count {ι : Type*} [Countable ι] {R : ι → Set T → Prop} (h : ∀ i, Often (R i)) :
    Often fun S => ∀ i, R i S := by
  choose f hf using h
  exact ⟨fun l => ⟨⋃ i, (f i l).val,countable_iUnion fun i => (f i l).property⟩,
    fun S cnt c i => hf i S cnt fun l m => (subset_iUnion _ i).trans (c l m)⟩

/-- The rule takes all splits of a finite list. The first part is
support for the parameter, the second is input to its rule. -/
theorem indexed {R : X → Set T → Prop} (E : List T → Set X)
    (small : ∀ l, (E l).Countable) (h : ∀ x, Often (R x)) :
    Often fun S => ∀ x, (∃ l, (∀ t ∈ l, t ∈ S) ∧ x ∈ E l) → R x S := by
  choose f hf using h
  let g : Rule T := fun l => ⟨⋃ n : ℕ, ⋃ x ∈ E (l.take n), (f x (l.drop n)).val,
    countable_iUnion fun _ => (small _).biUnion fun x _ => (f x _).property⟩
  refine ⟨g,?_⟩
  rintro S cnt c x ⟨l,m,hx⟩
  apply hf x S cnt
  intro t ht z hz
  apply c (l ++ t) (fun y hy => (List.mem_append.mp hy).elim (m _) (ht _))
  exact mem_iUnion.mpr ⟨l.length,mem_iUnion₂.mpr ⟨x,by simpa using hx,by simpa using hz⟩⟩

theorem finite {R : X → Set T → Prop} (E : Set T → Set X)
    (small : ∀ S, S.Countable → (E S).Countable)
    (support : ∀ S x, x ∈ E S → ∃ s ⊆ S, s.Finite ∧ x ∈ E s)
    (h : ∀ x, Often (R x)) :
    Often fun S => ∀ x ∈ E S, R x S := by
  apply (indexed (fun l => E {x | x ∈ l}) (fun l => small _ l.finite_toSet.countable) h).mono
  intro S hs x mem
  obtain ⟨s,sub,fin,m⟩ := support S x mem
  have eq : {y | y ∈ fin.toFinset.toList} = s := by ext; simp
  exact hs x ⟨fin.toFinset.toList,fun _ hy => sub (by simpa using hy),by rw [eq];exact m⟩

theorem in_set {R : T → Set T → Prop} (h : ∀ x, Often (R x)) :
    Often fun S => ∀ x ∈ S, R x S :=
  finite id (fun _ c => c) (fun _ x m =>
    ⟨{x},singleton_subset_iff.mpr m,finite_singleton _,mem_singleton _⟩) h

end Often

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i}
  {G : Geometry F} {C : AntichainChoice U}

def InternalAt (G : Geometry F) (C : AntichainChoice U) (S : Set (Tag A L U))
    (p : Cond F R) :=
  (∃ h : Standard G C S, Master F h.elementary i) ∧ Contains F (objects S) i p.plan

theorem Sparse.often (H : Sparse R (Tag A L U)) (G : Geometry F)
    (C : AntichainChoice U) [Nonempty U] :
    Often fun S => ∀ p : Cond F R, InternalAt G C S p → H.output p ⊆ S := by
  refine ⟨Kernel.both (fun _ => H),?_⟩
  rintro S _ cl p ⟨⟨h,m⟩,hp⟩
  exact Kernel.reflects (fun _ => H) h cl m (Classical.arbitrary U) hp [] (by simp)

end
end Moore.Iteration.Skolem
