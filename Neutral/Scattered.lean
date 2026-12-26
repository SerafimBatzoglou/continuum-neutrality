import Moore.PhiTree
/-! An uncountable family of possible nodes contains arbitrarily
large finite families forced incomparable at a common condition.
The proof takes a maximal potential chain, then restricts to one of its conflict neighborhoods with uncountable support. -/
namespace Neutral.Scatter
open Set Moore.FS
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] (T : NamedTree P X)

def apart (p : P) (x y : X) := x ≠ y ∧ ∀ q ≤ p, ¬(T.below q x y ∨ T.below q y x)
variable {T} {p q : P} {x y : X}

theorem apart.symm (a : apart T p x y) : apart T p y x :=
  ⟨a.1.symm,fun _ h e => a.2 _ h e.symm⟩

theorem apart.down (a : apart T p x y) (h : q ≤ p) : apart T q x y :=
  ⟨a.1,fun _ l => a.2 _ (l.trans h)⟩

structure Many (T : NamedTree P X) (C : P → X → Prop) : Prop where
  active : ∀ {p x}, C p x → T.active p x
  down : ∀ {p q x}, q ≤ p → C p x → C q x
  big : ¬ {x | ∃ p, C p x}.Countable

variable {C : P → X → Prop}

def cut (T : NamedTree P X) (C : P → X → Prop) (x : X) (q : P) (y : X) :=
  C q y ∧ C q x ∧ apart T q x y

theorem next (h : T.SmallChains) (m : Many T C) : ∃ x, Many T (cut T C x) := by
  let S := {x | ∃ p, C p x}
  let A (x y : X) := ¬∃ p, cut T C x p y
  have : Std.Symm A :=
    ⟨fun x y e ⟨p,u,v,a⟩ => e ⟨p,v,u,a.symm⟩⟩
  let B := {s : Set X | s ⊆ S ∧ s.Pairwise A}
  have z (D : Set (Set X)) (s : D ⊆ B) (d : IsChain (· ⊆ ·) D) :
      ∃ u ∈ B, ∀ v ∈ D, v ⊆ u := by
    refine ⟨⋃₀ D,⟨sUnion_subset fun v t => (s t).1,?_⟩,fun _ l => subset_sUnion_of_mem l⟩
    rintro x ⟨r,u,i⟩ y ⟨w,v,j⟩ n
    obtain ⟨t,g,b,e⟩ := d.directedOn _ u _ v
    exact (s g).2 (b i) (e j) n
  obtain ⟨r,⟨l,a⟩,max⟩ := zorn_subset B z
  have ch : T.ChainName (fun p x => x ∈ r ∧ C p x) := by
    refine ⟨fun _ _ t => m.active t.2,fun _ _ _ k t => ⟨t.1,m.down k t.2⟩,?_⟩
    rintro p x y ⟨u,e⟩ ⟨v,f⟩ n
    by_contra k
    exact a u v n ⟨p,f,e,n,fun q b t => k ⟨q,b,t⟩⟩
  have count : r.Countable := by
    apply (h _ ch).mono
    intro x v
    obtain ⟨p,u⟩ := l v
    exact ⟨p,v,u⟩
  by_contra! fail
  have small (x : X) : {y | ∃ p, cut T C x p y}.Countable := by
    by_contra b
    exact fail x ⟨fun v => m.active v.1,fun k v =>
      ⟨m.down k v.1,m.down k v.2.1,v.2.2.down k⟩,b⟩
  apply m.big
  apply (count.union (count.biUnion fun x _ => small x)).mono
  intro x u
  by_cases b : x ∈ ⋃ y ∈ r, {z | ∃ p, cut T C y p z}
  · exact .inr b
  have add : insert x r ∈ B :=
    ⟨insert_subset u l,a.insert_of_symm fun y e _ ⟨p,h,g,t⟩ =>
      b (mem_iUnion₂.mpr ⟨y,e,p,g,h,t.symm⟩)⟩
  exact .inl (max add (subset_insert _ _) (mem_insert _ _))

theorem many (h : T.SmallChains) (m : Many T C) (n : ℕ) :
    ∃ p, ∃ s : Finset X, s.card = n + 1 ∧ (∀ x ∈ s, C p x) ∧
      (↑s : Set X).Pairwise (apart T p) := by
  induction n generalizing C with
  | zero =>
    have ne : {x | ∃ p, C p x}.Nonempty := by
      by_contra b
      exact m.big (by rw [not_nonempty_iff_eq_empty.mp b]; exact countable_empty)
    obtain ⟨x,p,e⟩ := ne
    exact ⟨p,{x},by simp,by simpa using e,by simp⟩
  | succ n ih =>
    obtain ⟨x,k⟩ := next h m
    obtain ⟨p,s,c,v,a⟩ := ih k
    obtain ⟨y,t⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have out : x ∉ s := fun z => (v _ z).2.2.1 rfl
    refine ⟨p,insert x s,by rw [Finset.card_insert_of_notMem out,c],?_,?_⟩
    · simp only [Finset.forall_mem_insert]
      exact ⟨(v _ t).2.1,fun i j => (v _ j).1⟩
    have : Std.Symm (apart T p) := ⟨fun _ _ e => e.symm⟩
    rw [Finset.coe_insert]
    exact a.insert_of_symm fun _ e _ => (v _ e).2.2

end
end Neutral.Scatter
