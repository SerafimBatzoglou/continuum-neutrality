import Moore.Second

/-!
Input from Lambie-Hanson and Stejskalová, arXiv:2303.01366,
Definition 5.1 and Theorem 5.5. The published forcing theorem supplies
'AllBSpecial' in the random extension over PFA. We prove the reduction,
including padding and the exact strict cutoff in Moore's residual.
-/
namespace Neutral
open Moore Moore.Branches Set Cardinal
noncomputable section
variable {X : Type} {T : Tree X}

def Colors (T : Tree X) (f : X → ℕ) : Prop :=
  ∀ ⦃s t u⦄, T.rel s t → s ≠ t → T.rel s u → s ≠ u →
    f s = f t → f s = f u → T.rel t u ∨ T.rel u t

def AllBSpecial : Prop :=
  ∀ (Y : Type) (S : Tree Y), #Y = ℵ₁ → Function.Surjective S.ht → ∃ f, Colors S f

def padRel (T : Tree X) : X ⊕ Level → X ⊕ Level → Prop
  | .inl x, .inl y => T.rel x y
  | .inr i, .inr j => i ≤ j
  | _, _ => False

def pad (T : Tree X) : Tree (X ⊕ Level) where
  ht := Sum.elim T.ht id
  rel := padRel T
  refl x := by cases x with
    | inl x => exact T.refl x
    | inr i => exact le_rfl
  trans := by
    intro x y z a b
    cases x <;> cases y <;> cases z <;> simp only [padRel] at *
    · exact T.trans a b
    · exact a.trans b
  mono := by
    intro x y a
    cases x <;> cases y <;> simp only [padRel] at a
    · exact T.mono a
    · exact a
  pred x i h := by
    cases x with
    | inl x =>
      obtain ⟨y,a,b⟩ := T.pred x i h
      exact ⟨.inl y,a,b⟩
    | inr j => exact ⟨.inr i,h,rfl⟩
  unique := by
    intro x y z a b e
    cases x <;> cases y <;> cases z <;> simp only [padRel] at a b
    · exact congrArg Sum.inl (T.unique a b e)
    · exact congrArg Sum.inr e

theorem unpad (h : AllBSpecial) (D : Set Level) (T : Tree D) : ∃ f, Colors T f := by
  have size : #(D ⊕ Level) = ℵ₁ := by
    have b : #D ≤ ℵ₁ := (mk_subtype_le (· ∈ D)).trans_eq level_card
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id, level_card]
    exact le_antisymm ((add_le_add_left b _).trans_eq (Cardinal.add_eq_self
      (Cardinal.aleph0_le_aleph 1))) (le_add_self)
  obtain ⟨f,hf⟩ := h _ (pad T) size (fun i => ⟨.inr i,rfl⟩)
  refine ⟨fun x => f (.inl x), ?_⟩
  intro s t u a b c d e g
  exact hf (s := .inl s) (t := .inl t) (u := .inl u)
    a (fun eq => b (Sum.inl.inj eq)) c (fun eq => d (Sum.inl.inj eq)) e g

def Cone (T : Tree X) (f : X → ℕ) (s : X) : Set X :=
  {x | T.rel s x ∧ f s = f x}

theorem cone_chain {f : X → ℕ} (h : Colors T f) (s : X) : Chain T (Cone T f s) := by
  intro t u ht hu
  by_cases a : s = t
  · subst t; exact .inl hu.1
  by_cases b : s = u
  · subst u; exact .inr ht.1
  exact h ht.1 a hu.1 b ht.2 hu.2

theorem list_cones {D : Set Level} {S : Tree D} {f : D → ℕ} (h : Colors S f) :
    ∃ L : Level → Option (Branch S), ∀ s, (Cone S f s ∩ Residual L).Countable := by
  classical
  have step (i : Level) : ∃ o : Option (Branch S), ∀ p : i ∈ D,
      (Cone S f ⟨i,p⟩).Countable ∨
      ∃ B, o = some B ∧ ∀ x ∈ Cone S f ⟨i,p⟩, B.node (S.ht x) = x := by
    by_cases p : i ∈ D
    · by_cases c : (Cone S f ⟨i,p⟩).Countable
      · exact ⟨none,fun _ => .inl c⟩
      obtain ⟨B,b⟩ := chain_to_branch (cone_chain h _) c
      exact ⟨some B,fun _ => .inr ⟨B,rfl,b⟩⟩
    · exact ⟨none,fun q => (p q).elim⟩
  choose L spec using step
  refine ⟨L, ?_⟩
  intro s
  rcases spec s.val s.property with c|⟨B,e,b⟩
  · exact c.mono inter_subset_left
  have m : MapsTo S.ht (Cone S f s ∩ Residual L) (Iic s.val) :=
    fun x hx => le_of_not_gt fun a => hx.2 _ a B e (b _ hx.1)
  exact m.countable_of_injOn
    ((height_injective_on_chain (cone_chain h s)).mono inter_subset_left)
    (segment_countable _)

theorem root_choice (T : Tree X) (f : X → ℕ) :
    ∃ r : X → X, (∀ x, x ∈ Cone T f (r x)) ∧
      ∀ ⦃x y⦄, T.rel x y → f x = f y → r x = r y := by
  have step (x : X) : ∃ s, x ∈ Cone T f s ∧ ∀ t, x ∈ Cone T f t → T.ht s ≤ T.ht t := by
    obtain ⟨i,⟨s,hs,e⟩,m⟩ := wellFounded_lt.has_min
      (T.ht '' {t | x ∈ Cone T f t}) ⟨T.ht x,x,⟨T.refl x,rfl⟩,rfl⟩
    exact ⟨s,hs,fun t ht => e ▸ le_of_not_gt (m (T.ht t) ⟨t,ht,rfl⟩)⟩
  choose r mem least using step
  refine ⟨r,mem,?_⟩
  intro x y a e
  have b := T.trans (mem x).1 a
  have l := least y (r x) ⟨b,(mem x).2.trans e⟩
  have c := unique_below (mem y).1 a (l.trans (T.mono (mem x).1))
  exact T.unique b (mem y).1
    (le_antisymm (least x _ ⟨c,(mem y).2.trans e.symm⟩) l)

theorem certificate {D : Set Level} {S : Tree D} {f : D → ℕ} (h : Colors S f) :
    Certificate S := by
  obtain ⟨L,small⟩ := list_cones h
  choose e he using fun s => countable_iff_exists_injOn.mp (small s)
  obtain ⟨r,mem,root⟩ := root_choice S f
  refine ⟨L,fun x => Nat.pair (f x) (e (r x) x),?_⟩
  intro x y hx hy a p
  obtain ⟨eq,d⟩ := Nat.pair_eq_pair.mp p
  have b := root a eq
  rw [b] at d
  exact he (r y) ⟨b ▸ mem x,hx⟩ ⟨mem y,hy⟩ d

theorem AllBSpecial.phi (h : AllBSpecial) : Phi := by
  intro D T
  obtain ⟨_,hc⟩ := unpad h D T
  exact certificate hc

theorem AllBSpecial.literal (h : AllBSpecial) : Syntax.Holds Syntax.phi :=
  Syntax.phi_iff.mpr h.phi

end
end Neutral
