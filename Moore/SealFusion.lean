import Moore.SealNodes

/-!
# Sealing an arbitrary dense family by simultaneous extension

Each old node has a designated chain. Every tuple of indices of these
chains occurs as a requirement. Their unions meet the dense family
even if the old nodes originally stood at different heights.
-/

namespace Moore.PathFamily.Seal
open Branches Set
open scoped Classical
noncomputable section

variable {J : Type} {δ : Level} {r : J → Line} {A : Set (J → N)}

def Dense (δ : Level) (r : J → Line) (A : Set (J → N)) : Prop :=
  ∀ x : J → N, (∀ j, x j ∈ prior δ (r j)) →
    ∃ z ∈ A, ∀ j, z j ∈ prior δ (r j) ∧ Initial (x j) (z j)

def Covers (δ : Level) (r : J → Line) (A : Set (J → N)) (s : J → Set N) : Prop :=
  ∀ y : J → N, (∀ j, y j ∈ s j) →
    ∃ z ∈ A, ∀ j, z j ∈ prior δ (r j) ∧ Initial (z j) (y j)

abbrev Slot (δ : Level) (r : J → Line) (j : J) := ↥(prior δ (r j))
abbrev State (δ : Level) (r : J → Line) := ∀ j : J, Slot δ r j → Slot δ r j
abbrev Req (δ : Level) (r : J → Line) := (Iio δ) ⊕ (∀ j : J, Slot δ r j)

def Increases (x y : State δ r) : Prop :=
  ∀ j u, Initial (x j u).val (y j u).val

theorem Increases.refl (x : State δ r) : Increases x x := fun _ _ => Initial.refl _
theorem Increases.trans {x y z : State δ r} (h : Increases x y) (k : Increases y z) :
    Increases x z := fun j u => (h j u).trans (k j u)

def Met (A : Set (J → N)) (v : Req δ r) (x : State δ r) : Prop :=
  match v with
  | Sum.inl i => ∀ j u, i.val < (x j u).val.1
  | Sum.inr u => (fun j => (x j (u j)).val) ∈ A

theorem meet (l : Limit δ) (H : ∀ j, History δ (r j)) (d : Dense δ r A)
    (v : Req δ r) (x : State δ r) :
    ∃ y, Increases x y ∧ Met A v y := by
  cases v with
  | inl i =>
    have ex (j : J) (u : Slot δ r j) : ∃ y : Slot δ r j,
        Initial (x j u).val y.val ∧ i.val < y.val.1 := by
      obtain ⟨k,hk,kδ⟩ := l.2 _ (max_lt i.property ((H j).before (x j u).property))
      obtain ⟨y,my,hy⟩ := (H j).raise (x j u).property (lt_of_le_of_lt (le_max_right _ _) hk) kδ
      exact ⟨⟨y,k,kδ,my⟩,hy,((le_max_left _ _).trans_lt hk).trans_eq
        ((H j).ht k kδ y my).symm⟩
    choose y hy using ex
    exact ⟨y,fun j u => (hy j u).1,fun j u => (hy j u).2⟩
  | inr u =>
    obtain ⟨z,mz,hz⟩ := d (fun j => (x j (u j)).val) (fun _ => Subtype.property _)
    let y : State δ r := fun j a => if a = u j then ⟨z j,(hz j).1⟩ else x j a
    refine ⟨y,?_,?_⟩
    · intro j a
      by_cases e : a = u j
      · subst a
        simpa [y] using (hz j).2
      simp [y,e,Initial.refl]
    change (fun j => (y j (u j)).val) ∈ A
    simpa [y] using mz

theorem fusion [Finite J] (l : Limit δ) (H : ∀ j, History δ (r j)) (d : Dense δ r A) :
    ∃ f : ℕ → State δ r, f 0 = (fun _ u => u) ∧
      (∀ m n : ℕ, m ≤ n → Increases (f m) (f n)) ∧
      ∀ v, ∃ n, Met A v (f n) := by
  let : Countable (Iio δ) := (initial_countable _).to_subtype
  let (j : J) : Countable (Slot δ r j) := (H j).small.to_subtype
  let : Nonempty (Req δ r) := ⟨Sum.inl ⟨nat 0,l.1⟩⟩
  obtain ⟨v,hv⟩ := (countable_univ (α := Req δ r)).exists_eq_range univ_nonempty
  choose step hs using meet l H d
  let f : ℕ → State δ r := Nat.rec (fun _ u => u) (fun n x => step (v n) x)
  refine ⟨f,rfl,?_,?_⟩
  · intro m n mn
    induction n, mn using Nat.le_induction with
    | base => exact Increases.refl _
    | succ n _ ih => exact ih.trans (hs (v n) (f n)).1
  intro w
  obtain ⟨n,rfl⟩ := (show w ∈ range v from hv ▸ mem_univ w)
  exact ⟨n+1,(hs _ _).2⟩

def Good (δ : Level) (r : Line) (y : N) : Prop :=
  y.1 = δ ∧ ∀ x, Initial x y → x.1 < δ → x ∈ r x.1

theorem union_chain {b : Line} (h : History δ b) (x : ℕ → N)
    (old : ∀ n, x n ∈ prior δ b) (inc : ∀ m n : ℕ, m ≤ n → Initial (x m) (x n))
    (cof : ∀ i < δ, ∃ n, i < (x n).1) :
    ∃ y : N, Good δ b y ∧ ∀ n, Initial (x n) y := by
  choose g hg using fun i : Iio δ => cof i.val i.property
  let y : N := ⟨δ,fun i => (x (g i)).2 ⟨i.val,hg i⟩⟩
  have init (n : ℕ) : Initial (x n) y := by
    refine ⟨(h.before (old n)).le,?_⟩
    intro i hi ki
    rcases le_total n (g ⟨i,ki⟩) with l|l
    · exact (inc _ _ l).2 i hi (hg ⟨i,ki⟩)
    exact ((inc _ _ l).2 i (hg ⟨i,ki⟩) hi).symm
  refine ⟨y,⟨rfl,?_⟩,init⟩
  intro z hy hz
  obtain ⟨n,hn⟩ := cof _ hz
  exact h.lower (old n) (middle hy (init _) hn.le)

theorem simultaneous [Finite J] (l : Limit δ) (H : ∀ j, History δ (r j))
    (d : Dense δ r A) : ∃ s, (∀ j, Top δ (r j) (s j)) ∧ Covers δ r A s := by
  obtain ⟨f,first,inc,all⟩ := fusion l H d
  have ex (j : J) (u : Slot δ r j) :
      ∃ y : N, Good δ (r j) y ∧ ∀ n, Initial (f n j u).val y := by
    refine union_chain (H j) (fun n => (f n j u).val) (fun n => (f n j u).property)
      (fun m n mn => inc m n mn j u) ?_
    intro i hi
    obtain ⟨n,hn⟩ := all (.inl ⟨i,hi⟩)
    exact ⟨n,hn j u⟩
  choose y hy using ex
  refine ⟨fun j => range (y j),?_,?_⟩
  · intro j
    let _ : Countable (Slot δ r j) := (H j).small.to_subtype
    refine ⟨countable_range _,?_,fun e => (l.1.ne e.symm).elim,?_,fun _ n => (l.no n).elim⟩
    · rintro z ⟨u,rfl⟩
      exact (hy j u).1.1
    intro i hi z
    constructor
    · intro m
      let u : Slot δ r j := ⟨z,i,hi,m⟩
      have e := (hy j u).2 0
      rw [first] at e
      exact ⟨(H j).ht i hi _ m,_,mem_range_self u,e⟩
    rintro ⟨e,_,⟨u,rfl⟩,hz⟩
    exact e ▸ (hy j u).1.2 z hz (e.trans_lt hi)
  intro w hw
  choose u hu using hw
  obtain ⟨n,hn⟩ := all (.inr u)
  refine ⟨fun j => (f n j (u j)).val,hn,fun j => ⟨Subtype.property _,?_⟩⟩
  rw [← hu j]
  exact (hy j (u j)).2 n

theorem new_level {b : Line} (H : History δ b) : ∃ s, Top δ b s := by
  by_cases h : δ = nat 0
  · subst δ
    exact ⟨_,empty_level _⟩
  by_cases k : ∃ i, Next i δ
  · obtain ⟨i,hi⟩ := k
    exact ⟨_,successor_level H hi⟩
  have d : Dense δ (fun _ : Unit => b) univ :=
    fun x hx => ⟨x,mem_univ _,fun j => ⟨hx j,Initial.refl _⟩⟩
  obtain ⟨s,top,_⟩ := simultaneous (Limit.of_no h k) (fun _ => H) d
  exact ⟨_,top ()⟩

end
end Moore.PathFamily.Seal
