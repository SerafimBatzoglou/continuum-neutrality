import PaperII.HighPathWidth

/-!
# A uniform decision procedure over a forcing prefix

Every finite group of accepted tests has uncountably many
simultaneous realizations on its common cone. Maximality
allows deciding a new test on a refinement of any cone.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Forest
open Moore Moore.Branches Moore.PhiTree
open Neutral.Local (Traces)
variable {p q r : P} {T : Input P} {W : Listing P} {x y z : Node}

namespace Judge
abbrev Ask (P X : Type) := P × Family P X
abbrev Book (P X : Type) := Set (Ask P X)
variable {A B C : Family P X} {U V : Book P X}

def pass (A : Family P X) (F : Finset (Ask P X)) : Family P X :=
  fun p x => A p x ∧ ∀ d ∈ F, d.2 p x

def Fit (A : Family P X) (p : P) (U : Book P X) :=
  (∀ d ∈ U, Down d.2) ∧ ∀ F : Finset (Ask P X), (F : Set _) ⊆ U →
    ∀ q ≤ p, (∀ d ∈ F, q ≤ d.1) → Large (pass A F) q

def Max (A : Family P X) (p : P) (U : Book P X) :=
  Down A ∧ Maximal (Fit A p) U

theorem build (a : Down A) (m : Large A p) : ∃ U, Max A p U := by
  let S := {U | Fit A p U}
  have k (D : Set (Book P X)) (d : D ⊆ S) (c : IsChain (· ⊆ ·) D) :
      ∃ U ∈ S, ∀ u ∈ D, u ⊆ U := by
    refine ⟨⋃₀ D,⟨?_,?_⟩,fun _ => subset_sUnion_of_mem⟩
    · rintro z ⟨B,k,j⟩
      exact (d k).1 z j
    intro F
    by_cases w : F.Nonempty
    · have get (F : Finset (Ask P X)) (n : F.Nonempty) (b : (F : Set _) ⊆ ⋃₀ D) :
          ∃ B ∈ D, (F : Set _) ⊆ B := by
        induction F using Finset.induction_on with
        | empty => exact (Finset.not_nonempty_empty n).elim
        | @insert x F _ ih =>
          obtain ⟨B,o,u⟩ := mem_sUnion.mp (b (Finset.mem_insert_self _ _))
          by_cases h : F.Nonempty
          · obtain ⟨C,l,v⟩ := ih h (fun _ m => b (Finset.mem_insert_of_mem m))
            obtain ⟨Z,k,i,j⟩ := c.directedOn B o C l
            exact ⟨Z,k,by rw [Finset.coe_insert]; exact insert_subset (i u) (v.trans j)⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp h]
          exact ⟨B,o,by simpa using u⟩
      intro h
      obtain ⟨B,k,b⟩ := get F w h
      exact (d k).2 _ b
    rw [Finset.not_nonempty_iff_eq_empty.mp w]
    exact fun _ q l _ => (m.lower l).mono (fun _ _ _ h => ⟨h,by simp⟩)
  obtain ⟨U,z⟩ := zorn_subset S k
  exact ⟨U,a,z⟩

def Yes (U : Book P X) (q : P) (B : Family P X) := (q,B) ∈ U
def No (B : Family P X) (q : P) (x : X) := ∀ r ≤ q, ¬B r x
theorem no_down (B : Family P X) : Down (No B) :=
  fun _ _ _ l h _ k => h _ (k.trans l)

variable {F G : Finset (Ask P X)}

theorem Max.test (h : Max A p U) (q : P) (b : Down B) (n : ¬ Yes U q B) :
    ∃ F : Finset (Ask P X), (F : Set _) ⊆ U ∧ ∃ r ≤ p, r ≤ q ∧
      (∀ d ∈ F, r ≤ d.1) ∧ ¬ Large (fun t x => pass A F t x ∧ B t x) r := by
  by_contra! k
  apply n
  refine h.2.le_of_ge (y := insert (q,B) U) ?_ (subset_insert _ _) (mem_insert _ _)
  refine ⟨?_,?_⟩
  · rintro u (rfl|m)
    · exact b
    exact h.2.prop.1 _ m
  intro F w r l d
  by_cases m : (q,B) ∈ F
  · let G := F.erase (q,B)
    have s : (G : Set _) ⊆ U := by
      intro z a
      obtain ⟨i,j⟩ := Finset.mem_erase.mp a
      exact (w j).resolve_left i
    have u := k G s r l (d _ m) (fun _ i => d _ (Finset.mem_erase.mp i).2)
    refine u.mono ?_
    intro t _ x e
    refine ⟨e.1.1,?_⟩
    intro z i
    by_cases g : z = (q,B)
    · subst z
      exact e.2
    exact e.1.2 _ (Finset.mem_erase.mpr ⟨g,i⟩)
  apply h.2.prop.2 F _ r l d
  intro z i
  exact (w i).resolve_left (fun e => m (e ▸ i))

theorem Max.decide (h : Max A p U) (_l : q ≤ p) (d : Down B) :
    ∃ r ≤ q, Yes U r B ∨ Yes U r (No B) := by
  by_cases k : Yes U q B
  · exact ⟨q,le_rfl,.inl k⟩
  obtain ⟨F,m,t,b,c,e,n⟩ := h.test q d k
  obtain ⟨w,j,s,g,o⟩ := bounded n
  refine ⟨w,j.trans c,.inr ?_⟩
  by_contra z
  obtain ⟨G,a,r,k,u,i,y⟩ := h.test w (no_down B) z
  have v := h.2.prop.2 (F ∪ G) (by rw [Finset.coe_union]; exact union_subset m a) r k
    (fun d b => (Finset.mem_union.mp b).elim
      (fun z => u.trans (j.trans (e d z))) (i d))
  apply y
  intro q l S C
  obtain ⟨r',f,x,⟨a',u'⟩,n'⟩ := v q l (s ∪ S) (g.union C)
  refine ⟨r',f,x,⟨⟨a',fun d e => u' d (Finset.mem_union_right _ e)⟩,?_⟩,
    fun k => n' (.inr k)⟩
  intro y z d
  apply n'
  refine .inl (o y (z.trans (f.trans (l.trans u))) x ⟨⟨h.1 z a',?_⟩,d⟩)
  exact fun d i => h.2.prop.1 d (m i) z (u' d (Finset.mem_union_left _ i))

theorem Max.and (h : Max A p U) {s : P} {J : Type} (S : Finset J) {F : J → Family P X}
    (u : ∀ i ∈ S, Yes U q (F i)) (k : s ≤ q) (b : Down B)
    (m : ∀ r ≤ s, ∀ x, A r x → (∀ i ∈ S, F i r x) → B r x) : Yes U s B := by
  by_contra no
  obtain ⟨G,w,t,c,d,z,n⟩ := h.test s b no
  let E := S.image fun i => (q,F i)
  have g : (E : Set _) ⊆ U := by
    intro v a
    obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp a
    exact u _ j
  have e : ∀ v ∈ E, t ≤ v.1 := by
    intro v a
    obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp a
    exact d.trans k
  have v := h.2.prop.2 (G ∪ E) (by rw [Finset.coe_union]; exact union_subset w g) t c
    (fun i j => (Finset.mem_union.mp j).elim (z i) (e i))
  apply n
  refine v.mono ?_
  intro r l x a
  exact ⟨⟨a.1,fun d i => a.2 _ (Finset.mem_union_left _ i)⟩,
    m r (l.trans d) x a.1 (fun i o => a.2 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,o,rfl⟩)))⟩

theorem Max.lower (h : Max A p U) (y : Yes U q B) (l : r ≤ q) : Yes U r B :=
  h.and ({()} : Finset Unit) (F := fun _ => B) (fun _ _ => y) l
    (h.2.prop.1 _ y) (fun _ _ _ _ k => k () (by simp))

theorem Max.together (h : Max A p U) (k : q ≤ p) {J : Type} (S : Finset J)
    {F : J → Family P X} (u : ∀ i ∈ S, Yes U q (F i)) :
    Large (fun r x => A r x ∧ ∀ i ∈ S, F i r x) q := by
  let E := S.image fun i => (q,F i)
  have g : (E : Set _) ⊆ U := by
    intro v a
    obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp a
    exact u _ j
  have e : ∀ v ∈ E, q ≤ v.1 := by
    intro v a
    obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp a
    exact le_rfl
  refine (h.2.prop.2 E g q k e).mono ?_
  exact fun _ _ _ z => ⟨z.1,fun i j => z.2 _ (Finset.mem_image.mpr ⟨i,j,rfl⟩)⟩


theorem Max.mono (h : Max A p U) (u : Yes U q B) (d : Down C)
    (m : ∀ r ≤ q, ∀ x, B r x → C r x) : Yes U q C :=
  h.and ({()} : Finset Unit) (F := fun _ => B) (fun _ _ => u) le_rfl d
    (fun r l x _ k => m r l x (k () (by simp)))

theorem Max.large (h : Max A p U) (k : q ≤ p) (u : Yes U q B) : Large B q :=
  (h.together k ({()} : Finset Unit) (F := fun _ => B) (fun _ _ => u)).mono
    (fun _ _ _ y => y.2 () (by simp))

theorem Max.batch (h : Max A p U) (l : q ≤ p) {J : Type} (S : Finset J)
    (F : J → Family P X) (d : ∀ i, Down (F i)) :
    ∃ r ≤ q, ∀ i ∈ S, Yes U r (F i) ∨ Yes U r (No (F i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨q,le_rfl,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨r,k,z⟩ := ih
    obtain ⟨s,m,n⟩ := h.decide (k.trans l) (d i)
    refine ⟨s,m.trans k,?_⟩
    intro j b
    rcases Finset.mem_insert.mp b with rfl|a
    · exact n
    exact (z _ a).imp (fun v => h.lower v m) (fun v => h.lower v m)

end Judge

end Forest

end
end PaperII.HighPath
