import Moore.RelativeFuture
import Moore.Sparse

/-!
Sparse selectors for arbitrary ground witnesses. The witness may be
in a larger universe than the labels themselves. Choose the witnesses
only after selecting an antichain of pairs of conditions and labels.
-/
namespace Moore.Relative
open Set Traces Mixed.Block
open Iteration (Language Presentation Cond)
open Iteration.Skolem (Sparse)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B} {i : O}
  {R : Presentation F i} {Q P Idx V : Type} [Preorder Q] [Preorder P]
  {T : Template} {D : Plan T Idx} {vote : Q → Idx × ℕ → Bool → Prop}
  {X : Type*}

theorem Hit.symm {p q : Q} {a b : Label Idx V P} (h : Hit D vote p q a b) :
    Hit D vote q p b a := by
  obtain ⟨s,sp,sq,z,ok,m,n,r,t⟩ := h
  exact ⟨s,sq,sp,z,ok,n,m,t,r⟩

theorem Hit.refl {p : Q} {a : Label Idx V P} (ok : Check D.path (vote p) a.1) :
    Hit D vote p p a a := ⟨p,le_rfl,le_rfl,a,ok,le_rfl,le_rfl,le_rfl,le_rfl⟩

/-- A common strengthening of the two labels, validated at the same
prefix condition. -/
def Together (D : Plan T Idx) (vote : Q → Idx × ℕ → Bool → Prop)
    (s : Q) (a b : Label Idx V P) : Prop :=
  ∃ z : Label Idx V P, Check D.path (vote s) z.1 ∧
    value D.path z.1 ≤ value D.path a.1 ∧ value D.path z.1 ≤ value D.path b.1 ∧
    z.2 ≤ a.2 ∧ z.2 ≤ b.2

theorem Static.indices (cc : Static Q P D) (v : Votes vote) {I : Type}
    (q : I → Q) (a : I → Label Idx V P)
    (ok : ∀ i, Check D.path (vote (q i)) (a i).1)
    (anti : ∀ i j, i ≠ j → ¬ Hit D vote (q i) (q j) (a i) (a j)) (p : Q) :
    ∃ s ≤ p, {i | Continuum.Compatible s (q i)}.Countable := by
  by_contra! bad
  have g : Big q id p := by
    intro s sp cnt
    apply bad s sp
    apply cnt.mono
    exact fun t ht => ⟨t,ht,rfl⟩
  obtain ⟨i,j,ne,h⟩ := cc.pair v q id a ok g
  exact anti _ _ ne h

theorem Static.select (cc : Static Q P D) (v : Votes vote)
    (S : Set (Q × Label Idx V P))
    (ok : ∀ t ∈ S, Check D.path (vote t.1) t.2.1) :
    ∃ M ⊆ S, (∀ p, ∃ q ≤ p, {t : M | Continuum.Compatible q t.val.1}.Countable) ∧
      ∀ t ∈ S, ∃ u ∈ M, Hit D vote t.1 u.1 t.2 u.2 := by
  let sep := fun x y : Q × Label Idx V P => ¬ Hit D vote x.1 y.1 x.2 y.2
  let Y := {s : Set (Q × Label Idx V P) | s ⊆ S ∧ s.Pairwise sep}
  have up : ∀ c ⊆ Y, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ s ∈ Y, ∀ d ∈ c, d ⊆ s := by
    intro c sub chain _
    refine ⟨⋃₀ c,⟨sUnion_subset (fun t h => (sub h).1),?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    intro x hx y hy
    obtain ⟨s,hs,m⟩ := mem_sUnion.mp hx
    obtain ⟨t,ht,n⟩ := mem_sUnion.mp hy
    obtain ⟨u,hu,h,k⟩ := chain.directedOn s hs t ht
    exact (sub hu).2 (h m) (k n)
  obtain ⟨M,_,⟨sub,sepM⟩,mx⟩ := zorn_subset_nonempty Y up ∅ ⟨empty_subset _,by simp⟩
  refine ⟨M,sub,?_,?_⟩
  · exact cc.indices v (fun t : M => t.val.1) (fun t => t.val.2)
      (fun t => ok _ (sub t.property))
      (fun i j ne => sepM i.property j.property (fun e => ne (Subtype.ext e)))
  intro t ht
  by_contra! no
  have ins : insert t M ∈ Y := by
    refine ⟨insert_subset_iff.mpr ⟨ht,sub⟩,?_⟩
    rintro x (rfl|a) y (rfl|b) n
    · exact (n rfl).elim
    · exact no y b
    · exact fun h => no x a h.symm
    exact sepM a b n
  exact no t (mx ins (subset_insert _ _) (mem_insert _ _)) (Hit.refl (ok t ht))

theorem Static.selector (cc : Static (Cond F R) P D)
    {vote : Cond F R → Idx × ℕ → Bool → Prop} (v : Votes vote)
    (entry : X → Label Idx V P) (accept : Cond F R → X → Prop)
    (down : ∀ p q, q ≤ p → ∀ x, accept p x → accept q x)
    (ok : ∀ p x, accept p x → Check D.path (vote p) (entry x).1) :
    ∃ H : Sparse R X,
      (∀ p, ∀ x ∈ H.output p, accept p x) ∧
      ∀ p x, accept p x → ∃ q ≤ p, ∃ y ∈ H.output q,
        Together D vote q (entry x) (entry y) := by
  let S := {t : Cond F R × Label Idx V P | ∃ x, accept t.1 x ∧ entry x = t.2}
  obtain ⟨M,sub,cnt,hit⟩ := cc.select v S (by
    rintro t ⟨x,h,e⟩
    rw [← e]
    exact ok _ _ h)
  choose f good eq using fun t : M => show ∃ x, accept t.val.1 x ∧ entry x = t.val.2
    from sub t.property
  let H : Sparse R X := {
    output p := f '' {t | p ≤ t.val.1}
    down := fun h => image_mono (fun _ m => h.trans m)
    localCount := by
      intro p
      obtain ⟨q,qp,c⟩ := cnt p
      refine ⟨q,qp,(c.image f).mono ?_⟩
      rintro _ ⟨s,sq,t,st,rfl⟩
      exact ⟨t,⟨s,sq,st⟩,rfl⟩ }
  refine ⟨H,?_,?_⟩
  · rintro p _ ⟨t,pt,rfl⟩
    exact down _ _ pt _ (good t)
  intro p x hx
  obtain ⟨u,m,q,qp,qu,z,rest⟩ := hit (p,entry x) ⟨x,hx,rfl⟩
  refine ⟨q,qp,f ⟨u,m⟩,⟨⟨u,m⟩,qu,rfl⟩,?_⟩
  rw [eq]
  exact ⟨z,rest⟩

end
end Moore.Relative
