import Moore.Fork
import Mathlib.Data.Fintype.EquivFin

/-!
# Lifting from singleton entries to finite entries

First choose a delta system with each petal enumerated in the same
finite number of slots. A putative antichain has, over a maximal
centered family, conflicts with a fixed slot. Two compatible choices
then give two predecessors of the same later point.
-/

namespace Moore.Fiber
open Set Cardinal
open Continuum (CCC Compatible)
open Continuum.Delta

variable {I P X : Type} [Preorder P] {Y : P → X → X → Prop}

theorem thin_countable [Uncountable I] {K : Type} [Countable K] (f : I → K) :
    ∃ t : Set I, ¬t.Countable ∧ ∀ i ∈ t, ∀ j ∈ t, f i = f j := by
  have big : ℵ₀ < #(univ : Set I) := by rw [mk_univ,aleph0_lt_mk_iff]; infer_instance
  obtain ⟨t,_,ht,all⟩ := thin le_rfl univ big f (mk_le_aleph0_iff.mpr inferInstance)
  exact ⟨t,fun h => ht.not_ge (le_aleph0_iff_set_countable.mpr h),all⟩

theorem find_apart (f : Fork Y) (p : P) (S : Set (X × X)) (fs : S.Finite)
    (bad : ∀ q ≤ p, ¬ ∀ z ∈ S, Y q z.1 z.2) :
    ∃ q ≤ p, ∃ z ∈ S, Apart Y q z.1 z.2 := by
  induction S,fs using Set.Finite.induction_on generalizing p with
  | empty => exact (bad _ le_rfl (by simp)).elim
  | @insert z S _ _ ih =>
    by_cases h : Apart Y p z.1 z.2
    · exact ⟨_,le_rfl,z,mem_insert _ _,h⟩
    unfold Apart at h
    push Not at h
    obtain ⟨q,hq,hy⟩ := h
    have bad' (r) (hr : r ≤ q) : ¬∀ w ∈ S, Y r w.1 w.2 := by
      intro h
      apply bad r (hr.trans hq)
      intro w hw
      rcases hw with rfl|hw
      · exact f.down hr hy
      exact h _ hw
    obtain ⟨r,hr,w,hw,ha⟩ := ih q bad'
    exact ⟨r,hr.trans hq,w,mem_insert_of_mem _ hw,ha⟩

def Accept (Y : P → X → X → Prop) (p : P) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Y p x y

private theorem delta_entries [Uncountable I] {n : ℕ} (cc : CCC P) (f : Fork Y)
    (sing : Singles Y) (p : I → P) (A : I → Set X) (fin : ∀ i, (A i).Finite)
    (valid : ∀ i, Accept Y (p i) (A i)) (R : Set X) (root : ∀ i, R ⊆ A i)
    (dis : ∀ i j, i ≠ j → A i ∩ A j ⊆ R) (slot : ∀ i, A i ↪ Fin n) :
    ∃ i j, i ≠ j ∧ ∃ s, s ≤ p i ∧ s ≤ p j ∧ ∀ x ∈ A i, ∀ y ∈ A j, Y s x y := by
  classical
  by_contra! bad
  obtain ⟨b,hb⟩ := large_cone cc p
  obtain ⟨F,hF,hmax⟩ := centered_maximal hb
  let V := {i | Compatible b (p i)}
  have un : Uncountable V := subtype_uncountable (hb b le_rfl)
  choose q hq hq' using fun i : V => i.property
  let E (v : X × Fin n) (l : I) (s : P) := ∃ z : A l, z.val ∉ R ∧ slot l z = v.2 ∧
    Apart Y s v.1 z.val
  have ev (i : V) : ∃ r ≤ q i, ∃ v ∈ A i ×ˢ (univ : Set (Fin n)), (r,E v) ∈ F := by
    apply choose_event hF hmax (hq i) E _ ((fin i).prod finite_univ) {i.val}
      (countable_singleton _)
    · intro l hl r hr hr'
      have ne : i.val ≠ l := fun e => hl e.symm
      have no (s) (hs : s ≤ r) : ¬∀ z ∈ A i ×ˢ A l, Y s z.1 z.2 := by
        intro good
        obtain ⟨x,hx,y,hy,h⟩ := bad i l ne s (hs.trans (hr.trans (hq' i))) (hs.trans hr')
        exact h (good (x,y) ⟨hx,hy⟩)
      obtain ⟨s,hs,⟨x,y⟩,⟨hx,hy⟩,ha⟩ := find_apart f r _ ((fin i).prod (fin l)) no
      have out : y ∉ R := fun m =>
        ha _ le_rfl (f.down (hs.trans (hr.trans (hq' i))) (valid _ _ hx _ (root i m)))
      exact ⟨s,hs,(x,slot l ⟨y,hy⟩),⟨hx,mem_univ _⟩,⟨y,hy⟩,out,rfl,ha⟩
    · rintro v l r s hs ⟨z,hz,he,h⟩
      exact ⟨z,hz,he,h.down hs⟩
  choose r hr v hv he using ev
  obtain ⟨T,ht,all⟩ := thin_countable (fun i => (v i).2)
  have := subtype_uncountable ht
  have point (i : V) : Y (r i) (v i).1 (v i).1 :=
    f.down ((hr i).trans (hq' i)) (valid i _ (hv i).1 _ (hv i).1)
  obtain ⟨i,j,ne,s,si,sj,ok⟩ := sing (fun i : T => r i) (fun i : T => (v i).1)
    (fun i => point i)
  let H : Family I P := {(r i,E (v i)),(r j,E (v j))}
  have inc : H ⊆ F := by
    rintro z (rfl|rfl)
    · exact he i
    · exact he j
  have below : ∀ z ∈ H, s ≤ z.1 := by
    rintro z (rfl|rfl)
    · exact si
    · exact sj
  let L (z : X) := {l | z ∈ A l ∧ z ∉ R}
  have sparse (z : X) : (L z).Countable := by
    apply Set.Subsingleton.countable
    intro l hl k hk
    by_contra ne
    exact hl.2 (dis l k ne ⟨hl.1,hk.1⟩)
  let B := f.low (v i).1 ∪ f.low (v j).1
  have small : (⋃ z ∈ B, L z).Countable :=
    ((f.small _).union (f.small _)).biUnion fun z _ => sparse z
  obtain ⟨l,hl,t,ts,tl,good⟩ := hF H ((finite_singleton _).insert _) inc
    s (si.trans ((hr _).trans (hq _))) below _ small
  obtain ⟨z,out,eq,ha⟩ := good (r i,E (v i)) (Or.inl rfl) _ le_rfl
  obtain ⟨w,_,ew,hb'⟩ := good (r j,E (v j)) (Or.inr rfl) _ le_rfl
  have same : z = w := (slot l).injective
    (eq.trans ((all i i.property j j.property).trans ew.symm))
  subst w
  have nz : z.val ∉ B := fun h => hl (mem_iUnion₂.mpr ⟨z.val,h,z.property,out⟩)
  have diff : (v i).1 ≠ (v j).1 := by
    intro h
    have m := dis i.val j.val (fun e => ne (Subtype.ext (Subtype.ext e)))
      (show (v i).1 ∈ A i.val ∩ A j.val from ⟨(hv i).1,h.symm ▸ (hv j).1⟩)
    exact ha t le_rfl (f.down tl (valid _ _ (root l m) _ z.property))
  exact f.law (f.down (ts.trans si) (point i)) (f.down (ts.trans sj) (point j))
    (f.down tl (valid l _ z.property _ z.property)) (f.down ts ok) diff
    (fun h => nz (Or.inl h)) (fun h => nz (Or.inr h)) ha hb'

theorem finite_entries [Uncountable I] (cc : CCC P) (f : Fork Y) (sing : Singles Y)
    (p : I → P) (A : I → Set X) (fin : ∀ i, (A i).Finite)
    (valid : ∀ i, Accept Y (p i) (A i)) :
    ∃ i j, i ≠ j ∧ ∃ s, s ≤ p i ∧ s ≤ p j ∧ ∀ x ∈ A i, ∀ y ∈ A j, Y s x y := by
  classical
  obtain ⟨R,V,hv,big⟩ := finite_system A (aleph0_lt_mk_iff.mpr inferInstance) fin
  have : Uncountable V := aleph0_lt_mk_iff.mp big
  have slots (i : V) : ∃ n : ℕ, Nonempty (A i ↪ Fin n) := by
    let _ := (fin i).fintype
    exact ⟨_,⟨(Fintype.equivFin _).toEmbedding⟩⟩
  choose m hm using slots
  obtain ⟨T,ht,all⟩ := thin_countable m
  have : Uncountable T := subtype_uncountable ht
  obtain ⟨a⟩ := (inferInstance : Nonempty T)
  have num (i : T) : Nonempty (A i ↪ Fin (m a)) := by
    rw [← all i i.property a a.property]
    exact hm i
  have inj : Function.Injective (fun i : T => i.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨i,j,ne,h⟩ := delta_entries cc f sing (fun i : T => p i) (fun i : T => A i)
    (fun i => fin i) (fun i => valid i) R (fun i => hv.1 _ i.val.property)
    (fun i j ne => hv.2 _ i.val.property _ j.val.property (inj.ne ne))
    (fun i => Classical.choice (num i))
  exact ⟨i,j,inj.ne ne,h⟩

variable {K : Type} {Z : K → P → X → X → Prop}

/-- A disjoint sum with one graph in each copy. -/
def Across (Z : K → P → X → X → Prop) (p : P) (x y : K × X) :=
  x.1 = y.1 → Z x.1 p x.2 y.2

def acrossFork (f : ∀ k, Fork (Z k)) : Fork (Across Z) where
  down := fun {p q x y} l h e => (f x.1).down l (h e)
  symm := by
    rintro p ⟨i,x⟩ ⟨j,y⟩ h e
    change j = i at e
    subst j
    exact (f i).symm (h rfl)
  low x := Prod.mk x.1 '' (f x.1).low x.2
  small x := ((f x.1).small _).image _
  law := by
    rintro p ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ u v w t nexy a b c d
    have ik : i = k := by
      by_contra ne
      exact c p le_rfl fun e => (ne e).elim
    have jk : j = k := by
      by_contra ne
      exact d p le_rfl fun e => (ne e).elim
    subst j
    subst i
    exact (f k).law (u rfl) (v rfl) (w rfl) (t rfl) (fun he => nexy (congrArg (Prod.mk k) he))
      (fun h => a ⟨z,h,rfl⟩) (fun h => b ⟨z,h,rfl⟩)
      (fun q h h' => c q h (fun _ => h')) (fun q h h' => d q h (fun _ => h'))

theorem acrossSingles [Countable K] (single : ∀ k, Singles (Z k)) : Singles (Across Z) := by
  intro J inst p x good
  obtain ⟨S,hs,eq⟩ := thin_countable (fun i => (x i).1)
  have := subtype_uncountable hs
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  have ok (i : S) : Z (x a).1 (p i) (x i).2 (x i).2 := by
    rw [eq a a.property i i.property]
    exact good i rfl
  obtain ⟨i,j,ne,q,u,v,h⟩ := single _ (fun i : S => p i) (fun i : S => (x i).2) ok
  refine ⟨i,j,fun he => ne (Subtype.ext he),q,u,v,fun _ => ?_⟩
  rw [eq i i.property a a.property]
  exact h

end Moore.Fiber
