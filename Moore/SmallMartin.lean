import Moore.PhiInput

/-!
# Martin's axiom and countable directed covers

Use the usual dense-set formulation on a cone. Directed sets can
always be upward closed afterwards. First obtain the Knaster property
by meeting the cofinality requests on a large cone. Then use Martin's
axiom on the finite support product of countably many copies.
-/

namespace Moore.PhiTree
open Moore.Branches Moore.Fiber Set Cardinal
open Continuum (CCC Compatible)
open scoped Classical
noncomputable section

/-- Martin's axiom for at most ℵ₁ dense sets, localized below b. -/
def Martin : Prop :=
  ∀ (P : Type) [Preorder P], CCC P → ∀ b : P,
    ∀ (I : Type), #I ≤ ℵ₁ → ∀ D : I → Set P, (∀ i, ∀ p ≤ b, ∃ q ≤ p, q ∈ D i) →
      ∃ G : Set P, G.Nonempty ∧ DirectedOn (· ≥ ·) G ∧ G ⊆ Iic b ∧ ∀ i, ∃ p ∈ G, p ∈ D i

def DirectedCover (P : Type) [Preorder P] : Prop :=
  ∃ G : ℕ → Set P, (∀ n, DirectedOn (· ≥ ·) (G n)) ∧ ∀ p, ∃ n, p ∈ G n

namespace Martin
variable {P I : Type} [Preorder P]

theorem knaster (ma : Martin) (cc : CCC P) (f : I → P)
    {s : Set I} (big : ¬s.Countable) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∀ i ∈ t, ∀ j ∈ t, Compatible (f i) (f j) := by
  have large : #Level ≤ #s := level_card.le.trans
    (aleph_one_le_iff.mpr (aleph0_lt_mk_iff.mpr (subtype_uncountable big)))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp large
  let a : Level → I := fun i => (e i).val
  have ai : Function.Injective a := Subtype.val_injective.comp e.injective
  let _ := level_uncountable
  obtain ⟨b,hb⟩ := large_cone cc (f ∘ a)
  let D (i : Level) := {q | ∃ j, i < j ∧ q ≤ f (a j)}
  have dense (i) (p) (l : p ≤ b) : ∃ q ≤ p, q ∈ D i := by
    have no : ¬{j | Compatible p (f (a j))} ⊆ Iic i :=
      fun m => hb p l ((segment_countable i).mono m)
    obtain ⟨j,⟨q,qp,qj⟩,hi⟩ := not_subset.mp no
    exact ⟨q,qp,j,lt_of_not_ge hi,qj⟩
  obtain ⟨G,_,dir,_,hit⟩ := ma P cc b Level level_card.le D dense
  let V := {i | ∃ p ∈ G, p ≤ f (a i)}
  have un : ¬V.Countable := by
    intro c
    obtain ⟨i,bound⟩ := exists_strict_bound c
    obtain ⟨q,hq,j,ij,k⟩ := hit i
    exact ij.not_ge (bound j ⟨q,hq,k⟩).le
  refine ⟨a '' V,fun _ m => ?_,fun c => un (countable_of_injective_of_countable_image ai.injOn c),?_⟩
  · obtain ⟨i,_,rfl⟩ := m
    exact (e i).property
  rintro _ ⟨i,⟨p,hp,l⟩,rfl⟩ _ ⟨j,⟨q,hq,k⟩,rfl⟩
  obtain ⟨r,_,u,v⟩ := dir p hp q hq
  exact ⟨r,u.trans l,v.trans k⟩

theorem finite_knaster (ma : Martin) (cc : CCC P) (f : I → ℕ → P)
    {s : Set I} (big : ¬s.Countable) (n : ℕ) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∀ i ∈ t, ∀ j ∈ t, ∀ k < n, Compatible (f i k) (f j k) := by
  induction n with
  | zero => exact ⟨s,Subset.rfl,big,fun _ _ _ _ k h => (Nat.not_lt_zero k h).elim⟩
  | succ n ih =>
    obtain ⟨t,sub,u,match'⟩ := ih
    obtain ⟨v,vt,z,l⟩ := ma.knaster cc (fun i => f i n) u
    refine ⟨v,vt.trans sub,z,?_⟩
    intro i hi j hj k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|lt
    · exact l i hi j hj
    exact match' i (vt hi) j (vt hj) k lt

/-- Only the entries below length matter. -/
structure Seq (P : Type) where
  len : ℕ
  data : ℕ → P

instance : Preorder (Seq P) where
  le x y := y.len ≤ x.len ∧ ∀ k < y.len, x.data k ≤ y.data k
  le_refl _ := ⟨le_rfl,fun _ _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,fun i l => (h.2 i (l.trans_le k.1)).trans (k.2 i l)⟩

theorem sequence_ccc (ma : Martin) (cc : CCC P) : CCC (Seq P) := by
  intro s anti
  have row (n : ℕ) : {x ∈ s | x.len = n}.Countable := by
    by_contra un
    obtain ⟨t,sub,big,match'⟩ := ma.finite_knaster cc Seq.data un n
    have inf : t.Infinite := fun fin => big fin.countable
    obtain ⟨x,hx⟩ := inf.nonempty
    obtain ⟨y,hy,ne⟩ := (inf.sdiff (finite_singleton x)).nonempty
    have choices (k) : ∃ p, k < n → p ≤ x.data k ∧ p ≤ y.data k := by
      by_cases h : k < n
      · obtain ⟨p,l,u⟩ := match' x hx y hy k h
        exact ⟨p,fun _ => ⟨l,u⟩⟩
      exact ⟨x.data k,fun k' => (h k').elim⟩
    choose f hf using choices
    have xn := (sub hx).2
    have yn := (sub hy).2
    exact anti (sub hy).1 (sub hx).1 ne ⟨⟨n,f⟩,
      ⟨yn.le,fun k hk => (hf k (hk.trans_eq yn)).2⟩,
      ⟨xn.le,fun k hk => (hf k (hk.trans_eq xn)).1⟩⟩
  apply (countable_iUnion row).mono
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨x.len,hx,rfl⟩

theorem cover (ma : Martin) (cc : CCC P) (sz : #P ≤ ℵ₁) : DirectedCover P := by
  cases isEmpty_or_nonempty P with
  | inl emp =>
    exact ⟨fun _ => ∅,fun _ _ h => h.elim,fun p => isEmptyElim p⟩
  | inr ne =>
    let b : Seq P := ⟨0,fun _ => ne.some⟩
    let D (p : P) := {x : Seq P | ∃ n < x.len, x.data n = p}
    have dense (p) (q) (_ : q ≤ b) : ∃ r ≤ q, r ∈ D p := by
      let f (k : ℕ) := if k = q.len then p else q.data k
      refine ⟨⟨q.len+1,f⟩,⟨Nat.le_succ _,?_⟩,q.len,Nat.lt_succ_self _,?_⟩
      · exact fun k h => by simp [f,h.ne]
      simp [f]
    obtain ⟨H,_,dir,_,hit⟩ := ma _ (ma.sequence_ccc cc) b P sz D dense
    let G (n : ℕ) := {p | ∃ q ∈ H, n < q.len ∧ q.data n = p}
    refine ⟨G,?_,?_⟩
    · rintro n _ ⟨x,hx,nx,rfl⟩ _ ⟨y,hy,ny,rfl⟩
      obtain ⟨z,m,h,k⟩ := dir _ hx _ hy
      exact ⟨z.data n,⟨z,m,nx.trans_le h.1,rfl⟩,h.2 n nx,k.2 n ny⟩
    intro p
    obtain ⟨q,m,n,nq,eq⟩ := hit p
    exact ⟨n,q,m,nq,eq⟩

end Martin
end
end Moore.PhiTree

