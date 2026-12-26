import Moore.SmallPFA
import Moore.Along
import Moore.RelativeBase

/-!
# Properness over a countably directed closed projection

For each internal maximal antichain, close the countable hull
under a refinement leaving only countably many compatible projections
and under the corresponding members of the antichain.
-/

namespace Moore.PhiTree.Collapse
open Set Game.Forced Continuum
open scoped Classical
noncomputable section
variable {P Q : Type} [Preorder P] [Preorder Q]

def Closed (Q : Type) [Preorder Q] : Prop :=
  ∀ s : Set Q, s.Countable → s.Nonempty → DirectedOn (· ≥ ·) s → ∃ r, ∀ q ∈ s, r ≤ q

/-- A countable part of an arbitrary downward directed family has
a lower bound. The full family can have arbitrary cardinality. -/
theorem Closed.lower (h : Closed Q) {G s : Set Q} (dir : DirectedOn (· ≥ ·) G)
    (cnt : s.Countable) (ne : s.Nonempty) (sub : s ⊆ G) : ∃ q, ∀ p ∈ s, q ≤ p := by
  obtain ⟨f,eq⟩ := cnt.exists_eq_range ne
  have m (n) : f n ∈ G := sub (eq.symm ▸ mem_range_self n)
  have ex (n : ℕ) (x : G) : ∃ y : G, y ≤ x ∧ y.val ≤ f n := by
    obtain ⟨y,my,l,k⟩ := dir _ x.property _ (m n)
    exact ⟨⟨y,my⟩,l,k⟩
  choose step st using ex
  let u : ℕ → G := Nat.rec ⟨f 0,m 0⟩ step
  have dec : Antitone u := antitone_nat_of_succ_le fun n => (st n (u n)).1
  let a (n) := (u n).val
  have directed : DirectedOn (· ≥ ·) (range a) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,mem_range_self (max i j),dec (le_max_left _ _),dec (le_max_right _ _)⟩
  obtain ⟨q,l⟩ := h _ (countable_range a) (range_nonempty _) directed
  rw [eq]
  refine ⟨q,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (l _ (mem_range_self (n+1))).trans (st n (u n)).2

theorem Closed.cover (h : Closed Q) : Relative.Cover Q := by
  intro I inst D b dense
  have meet : Along b fun G => ∀ i, ∃ p ∈ G, p ∈ D i :=
    Along.count fun i => Along.one (D i) (dense i)
  obtain ⟨G,a,w⟩ := meet.exists_chain
  choose p m d using w
  have sub : insert b (range p) ⊆ G := insert_subset a.mem (range_subset_iff.mpr m)
  obtain ⟨q,k⟩ := h.lower a.dir ((countable_range p).insert b) (insert_nonempty ..) sub
  exact ⟨q,k b (mem_insert _ _),fun i => ⟨{p i},countable_singleton _,
    singleton_subset_iff.mpr (d i),fun r rq =>
      ⟨p i,rfl,r,le_rfl,rq.trans (k _ (mem_insert_of_mem _ (mem_range_self i)))⟩⟩⟩

/-- Meet all local thinning requirements within the countable part
of Q. The final lower bound is allowed to lie outside that part. -/
theorem Closed.internal (h : Closed Q) {U : Set Q} (cnt : U.Countable)
    {I : Type} [Countable I] (D : I → Q → Prop) (b : Q) (mb : b ∈ U)
    (dense : ∀ i, ∀ x ∈ U, ∃ y ∈ U, y ≤ x ∧ D i y) :
    ∃ q ≤ b, ∀ i, ∃ r, q ≤ r ∧ D i r := by
  let p : U := ⟨b,mb⟩
  have pay : Along p fun g => ∀ i, ∃ x ∈ g, D i x.val := by
    apply Along.count
    intro i
    apply Along.one {x : U | D i x.val}
    intro x _
    obtain ⟨y,m,l,d⟩ := dense i _ x.property
    exact ⟨⟨y,m⟩,l,d⟩
  obtain ⟨G,a,met⟩ := pay.exists_chain
  have dir : DirectedOn (· ≥ ·) (Subtype.val '' G) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,m,u,v⟩ := a.dir _ hx _ hy
    exact ⟨z.val,mem_image_of_mem _ m,u,v⟩
  have sub : Subtype.val '' G ⊆ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨q,k⟩ := h _ (cnt.mono sub) ⟨p.val,mem_image_of_mem _ a.mem⟩ dir
  refine ⟨q,k p.val (mem_image_of_mem _ a.mem),?_⟩
  intro i
  obtain ⟨x,m,d⟩ := met i
  exact ⟨x.val,k _ (mem_image_of_mem _ m),d⟩

theorem Closed.proper (h : Closed Q) (f : P → Q) (mono : Monotone f)
    (lift : ∀ p r, r ≤ f p → ∃ u ≤ p, f u ≤ r)
    (small : ∀ A : Set P, A.Pairwise Incompatible → ∀ b : Q,
      ∃ r ≤ b, {p : A | Compatible r (f p.val)}.Countable) : Proper P := by
  choose A sub anti hit using (Continuum.antichain (P := P))
  choose lower le count using fun D => small _ (anti D)
  let X := P ⊕ Q ⊕ Set P
  let cond : P → X := Sum.inl
  let base : Q → X := fun r => .inr (.inl r)
  let req : Set P → X := fun D => .inr (.inr D)
  let rules : X → X → Set X := fun x y =>
    match x,y with
    | .inl p,_ => {base (f p)}
    | .inr (.inl q),.inr (.inr D) =>
        insert (base (lower D q))
          ((fun p : A D => cond p.val) '' {p : A D | Compatible (lower D q) (f p.val)})
    | _,_ => ∅
  have cnt (x y : X) : (rules x y).Countable := by
    rcases x with p|(q|a)
    · exact countable_singleton _
    · rcases y with p|(r|D)
      · exact countable_empty
      · exact countable_empty
      exact ((count D q).image _).insert _
    exact countable_empty
  let op (a : Finset X) := ⋃ x ∈ (↑a : Set X), ⋃ y ∈ (↑a : Set X), rules x y
  have co (a) : (op a).Countable :=
    a.finite_toSet.countable.biUnion fun x _ => a.finite_toSet.countable.biUnion fun y _ => cnt x y
  refine ⟨X,cond,req,op,Sum.inl_injective,co,?_⟩
  intro M cm closed p hp
  have rule {x y : X} (m : x ∈ M) (n : y ∈ M) : rules x y ⊆ M := by
    apply Subset.trans _ (closed {x,y} (by simp [insert_subset_iff,m,n]))
    exact fun _ u => mem_iUnion₂.mpr ⟨x,by simp,mem_iUnion₂.mpr ⟨y,by simp,u⟩⟩
  let U := base ⁻¹' M
  let J := req ⁻¹' M
  have cq : U.Countable := cm.preimage
    (show Function.Injective base from Sum.inr_injective.comp Sum.inl_injective)
  have cj : J.Countable := cm.preimage
    (show Function.Injective req from Sum.inr_injective.comp Sum.inr_injective)
  let _ := cj.to_subtype
  let paid := fun j : J => fun s : Q =>
    ∀ x ∈ A j.val, Compatible s (f x) → cond x ∈ M
  have dense (j : J) (q) (mq : q ∈ U) : ∃ r ∈ U, r ≤ q ∧ paid j r := by
    have add := rule (show base q ∈ M from mq) (show req j.val ∈ M from j.property)
    refine ⟨lower j.val q,add (mem_insert _ _),le _ _,?_⟩
    intro x hx comp
    exact add (mem_insert_of_mem _ (mem_image_of_mem _ (show
      (⟨x,hx⟩ : A j.val) ∈ {p | Compatible (lower j.val q) (f p.val)} from comp)))
  have fp : f p ∈ U := rule hp hp (mem_singleton _)
  obtain ⟨s,sl,met⟩ := h.internal cq paid (f p) fp dense
  obtain ⟨q,qp,fq⟩ := lift p s sl
  refine ⟨q,qp,?_⟩
  intro D md denseD r rq
  obtain ⟨t,st,k⟩ := met ⟨D,md⟩
  obtain ⟨x,xr,mx⟩ := denseD r
  obtain ⟨d,m,z,zx,zd⟩ := hit D x mx
  have comp : Compatible t (f d) :=
    ⟨f z,(mono (zx.trans (xr.trans rq))).trans (fq.trans st),mono zd⟩
  exact ⟨d,sub _ m,k d m comp,z,zx.trans xr,zd⟩

end
end Moore.PhiTree.Collapse

