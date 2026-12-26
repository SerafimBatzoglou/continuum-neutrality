import Moore.Mixed

/-!
Finite-support products of selected nodes. An arbitrary extra preorder
can carry any fixed finite product of future trees. The independence
hypotheses only concern finite products.
-/
namespace Moore.Mixed
open Set Cardinal Moore.Branches Moore.Fiber
open Continuum (CCC Compatible Cohen)
open Continuum.Delta
variable {P K V X J : Type} [Preorder P] {N : K → Type}

structure Positive (T : ∀ k, Tree (N k)) where
  supp : Set K
  fin : supp.Finite
  val : ∀ k, N k

namespace Positive
variable {T : ∀ k, Tree (N k)}

instance : Preorder (Positive T) where
  le p q := q.supp ⊆ p.supp ∧ ∀ k ∈ q.supp, (T k).rel (q.val k) (p.val k)
  le_refl p := ⟨Subset.rfl,fun k _ => (T k).refl _⟩
  le_trans _ _ _ a b :=
    ⟨b.1.trans a.1,fun k hk => (T k).trans (b.2 k hk) (a.2 k (b.1 hk))⟩

theorem compat {p q : Positive T}
    (agree : ∀ k ∈ p.supp ∩ q.supp, Comp (T k) (p.val k) (q.val k)) :
    Compatible p q := by
  classical
  have ex (k) : ∃ z : N k, (k ∈ p.supp → (T k).rel (p.val k) z) ∧
      (k ∈ q.supp → (T k).rel (q.val k) z) := by
    by_cases a : k ∈ p.supp
    · by_cases b : k ∈ q.supp
      · rcases agree k ⟨a,b⟩ with h|h
        · exact ⟨q.val k,fun _ => h,fun _ => (T k).refl _⟩
        · exact ⟨p.val k,fun _ => (T k).refl _,fun _ => h⟩
      · exact ⟨p.val k,fun _ => (T k).refl _,fun m => (b m).elim⟩
    · exact ⟨q.val k,fun m => (a m).elim,fun _ => (T k).refl _⟩
  choose f u v using ex
  exact ⟨⟨_,p.fin.union q.fin,f⟩,⟨subset_union_left,u⟩,⟨subset_union_right,v⟩⟩

def Normal (T : ∀ k, Tree (N k)) :=
  ∀ k x i, ∃ y, (T k).rel x y ∧ i ≤ (T k).ht y

theorem dense (h : Normal T) (p : Positive T) (k : K) (i : Level) :
    ∃ q ≤ p, k ∈ q.supp ∧ i ≤ (T k).ht (q.val k) := by
  classical
  obtain ⟨x,u,v⟩ := h k (p.val k) i
  let q : Positive T := ⟨insert k p.supp,p.fin.insert _,Function.update p.val k x⟩
  refine ⟨q,⟨subset_insert _ _,?_⟩,mem_insert _ _,by simpa [q]⟩
  intro j _
  by_cases e : j = k
  · subst j
    simpa [q] using u
  · simpa [q,e] using (T j).refl (p.val j)

theorem generic {G : Set (Positive T)}
    (dir : ∀ p ∈ G, ∀ q ∈ G, Compatible p q) (k : K)
    (cover : ∀ i, ∃ p ∈ G, k ∈ p.supp ∧ i ≤ (T k).ht (p.val k)) : Run.NodeFilter (T k) := by
  refine ⟨{x | ∃ p ∈ G, k ∈ p.supp ∧ x = p.val k},?_,?_⟩
  · rintro _ ⟨p,hp,pk,rfl⟩ _ ⟨q,hq,qk,rfl⟩
    obtain ⟨z,u,v⟩ := dir p hp q hq
    exact ⟨z.val k,u.2 k pk,v.2 k qk⟩
  · intro i
    obtain ⟨p,hp,hk,h⟩ := cover i
    exact ⟨p.val k,⟨p,hp,hk,rfl⟩,h⟩

def FiniteJoint (T : ∀ k, Tree (N k)) (P : Type) [Preorder P] (R : X → X → Prop) :=
  ∀ (r : Set K), r.Finite → ∀ {I : Type} [Uncountable I]
    (p : I → P) (x : I → X) (f : I → ∀ k : r, N k.val),
    ∃ i j, i ≠ j ∧ Compatible (p i) (p j) ∧ R (x i) (x j) ∧
      ∀ k : r, Comp (T k.val) (f i k) (f j k)

theorem joint {R : X → X → Prop} (h : FiniteJoint T P R)
    {I : Type} [Uncountable I] (p : I → P × Positive T) (x : I → X) :
    ∃ i j, i ≠ j ∧ Compatible (p i) (p j) ∧ R (x i) (x j) := by
  obtain ⟨r,t,sys,big⟩ := finite_system (fun i => (p i).2.supp)
    (aleph0_lt_mk_iff.mpr inferInstance) (fun i => (p i).2.fin)
  have un : Uncountable t := aleph0_lt_mk_iff.mp big
  obtain ⟨k⟩ := (inferInstance : Nonempty t)
  have small := (p k).2.fin.subset (sys.1 _ k.property)
  obtain ⟨i,j,ne,⟨u,ui,uj⟩,hit,eq⟩ := h r small (fun i : t => (p i).1)
    (fun i => x i) (fun i s => (p i).2.val s.val)
  have n : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  have cp : Compatible (p i).2 (p j).2 := compat fun a ha =>
    eq ⟨a,sys.2 i i.property j j.property n ha⟩
  obtain ⟨v,vi,vj⟩ := cp
  exact ⟨i,j,n,⟨(u,v),⟨ui,vi⟩,⟨uj,vj⟩⟩,hit⟩

theorem product_ccc {U : Tree X} {tag : X → J}
    (same : ∀ {x y}, U.rel x y → tag x = tag y) (split : Split U)
    (base : FiniteJoint T P (fun _ _ : Unit => True))
    (extra : ∀ j, FiniteJoint T P (fun x y : {x // tag x = j} => Comp U x.val y.val)) :
    CCC ((P × Positive T) × Color U) := by
  apply mixed_ccc (tag := tag)
  refine ⟨same,split,?_,?_⟩
  · apply Moore.FS.ccc_of_pair
    intro I inst p
    obtain ⟨i,j,ne,c,_⟩ := joint base p (fun _ => ())
    exact ⟨i,j,ne,c⟩
  · intro I inst p x eq
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact joint (extra (tag (x i))) p (fun k => ⟨x k,eq k i⟩)

end Positive

theorem with_cohen (cc : CCC P) : CCC (P × Cohen V Bool) := by
  classical
  apply Moore.FS.ccc_of_pair
  intro I inst f
  obtain ⟨r,t,sys,big⟩ := finite_system (fun i => (f i).2.supp)
    (aleph0_lt_mk_iff.mpr inferInstance) (fun i => (f i).2.fin)
  have un : Uncountable t := aleph0_lt_mk_iff.mp big
  obtain ⟨k⟩ := (inferInstance : Nonempty t)
  let _ := ((f k).2.fin.subset (sys.1 _ k.property)).to_subtype
  obtain ⟨s,hs,eq⟩ := thin_countable (fun i : t => fun a : r => (f i).2.val a.val)
  have uc := subtype_uncountable hs
  obtain ⟨i,j,diff,u,ui,uj⟩ := ccc_pair cc (fun i : s => (f i.val).1)
  have ne : i.val.val ≠ j.val.val := fun e => diff (Subtype.ext (Subtype.ext e))
  have co : Compatible (f i.val).2 (f j.val).2 := by
    refine Cohen.compat (fun a ha => ?_)
    exact congrFun (eq i i.property j j.property)
      ⟨a,sys.2 _ i.val.property _ j.val.property ne ha⟩
  obtain ⟨v,vi,vj⟩ := co
  exact ⟨i.val,j.val,ne,(u,v),⟨ui,vi⟩,⟨uj,vj⟩⟩

end Moore.Mixed
