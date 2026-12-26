import Moore.SealRecursion

/-!
# Reflection of finite products

At a correctly guessing limit we need every earlier tuple to
have a coded extension in the guessed family. We close under a
single selected witness per tuple. We never require an entire
uncountable collection of codes to lie below a countable ordinal.
-/

namespace Moore.PathFamily.Seal
open Branches Set
open scoped Classical
noncomputable section

variable {e : Code} {D : Level → Set Level} {G : Grid} {δ : Level}
    {n : ℕ} {p : Fin n → Path}

theorem reflect {X : Set Level} (stat : IsStationary X)
    {U : Set Level} (hc : U.Countable) {S : Level → Set Level} (hs : ∀ i, (S i).Countable) :
    ∃ δ ∈ X, Limit δ ∧ (∀ j ∈ U, j < δ) ∧ ∀ i < δ, ∀ j ∈ S i, j < δ := by
  choose f hf using fun i => exists_strict_bound ((hs i).insert i)
  let club := {δ : Level | (∀ j ∈ insert (nat 0) U, j < δ) ∧ ∀ i < δ, f i < δ}
  have c : IsClub club := by
    apply (Continuum.Language.club_iff club).mpr
    constructor
    · intro i
      obtain ⟨j,m,h⟩ := closure_point f ((hc.insert (nat 0)).insert i)
      exact ⟨j,(m i (mem_insert _ _)).not_gt,fun k hk => m k (mem_insert_of_mem _ hk),h⟩
    rintro i ⟨⟨j,ji,hj⟩,unb⟩
    refine ⟨fun k m => (hj.1 k m).trans ji,?_⟩
    intro k ki
    obtain ⟨u,ku,ui,hu⟩ := unb k ki
    exact (hu.2 _ ku).trans ui
  obtain ⟨δ,m,a,b⟩ := stat c
  exact ⟨δ,m,⟨a _ (mem_insert _ _),fun i hi =>
    ⟨f i,hf i i (mem_insert _ _),b i hi⟩⟩,
    fun j h => a j (mem_insert_of_mem _ h),fun i hi j h =>
      (hf i j (mem_insert_of_mem _ h)).trans (b i hi)⟩

theorem separate (inj : Function.Injective p) : ∃ U : Set Level, U.Countable ∧
    ∀ δ, (∀ i ∈ U, i < δ) → Function.Injective (fun j => seg (p j) δ) := by
  have ex (j k : Fin n) : ∃ i, j ≠ k → p j i ≠ p k i := by
    by_cases h : j = k
    · exact ⟨nat 0,fun g => (g h).elim⟩
    obtain ⟨i,m⟩ := Function.ne_iff.mp (inj.ne h)
    exact ⟨i,fun _ => m⟩
  choose g hg using ex
  refine ⟨range (Function.uncurry g),countable_range _,?_⟩
  intro δ h j k eq
  by_contra ne
  exact hg j k ne (seg_eq.mp eq _ (h _ (mem_range_self (j,k))))

def earlier (G : Grid) (p : Fin n → Path) (β : Level) : Set (Fin n → N) :=
  {x | ∀ j, x j ∈ prior β (line G (p j))}

theorem earlier_count (R : ∀ δ, Rule e (D δ) δ G (G δ)) (p : Fin n → Path) (β : Level) :
    (earlier G p β).Countable :=
  countable_pi (s := fun j => prior β (line G (p j)))
    fun j => (history (δ := β) (fun i _ => R i) (p j)).small

theorem earlier_bound (pos : 0 < n) (l : Limit δ) {x : Fin n → N}
    (m : x ∈ earlier G p δ) : ∃ i < δ, x ∈ earlier G p i := by
  choose a ha h using m
  obtain ⟨j,_,big⟩ := Finset.exists_max_image Finset.univ a ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  obtain ⟨i,li,hi⟩ := l.2 _ (ha j)
  exact ⟨i,hi,fun k => ⟨a k,(big k (Finset.mem_univ k)).trans_lt li,h k⟩⟩

def extensions (e : Code) (p : Fin n → Path) (G : Grid) (w : (Fin n → N) → (Fin n → N))
    (i : Level) : Set Level :=
  range (fun j : Fin n => e.bit j.val i) ∪
    (fun x => e.tuple (w x)) '' earlier G p i ∪
    (⋃ j, (fun x => (w x j).1) '' earlier G p i)

theorem reflect_extension (R : ∀ δ, Rule e (D δ) δ G (G δ))
    (pos : 0 < n) (inj : Function.Injective p) (w : (Fin n → N) → (Fin n → N))
    {X : Set Level} (stat : IsStationary X) :
    ∃ δ ∈ X, Limit δ ∧ Function.Injective (fun j => seg (p j) δ) ∧ e (.inl n) < δ ∧
      (∀ (j : Fin n) i, i < δ → e.bit j.val i < δ) ∧
      ∀ x ∈ earlier G p δ, e.tuple (w x) < δ ∧ ∀ j, (w x j).1 < δ := by
  obtain ⟨U,hU,distinct⟩ := separate inj
  have count (i) : (extensions e p G w i).Countable := by
    have c := earlier_count R p i
    exact ((countable_range _).union (c.image _)).union (countable_iUnion fun _ => c.image _)
  obtain ⟨δ,m,l,b,a⟩ := reflect stat (hU.insert (e (.inl n))) count
  refine ⟨δ,m,l,distinct δ (fun j hj => b j (mem_insert_of_mem _ hj)),
    b _ (mem_insert _ _),?_,?_⟩
  · exact fun j i hi => a i hi _ (Or.inl (Or.inl (mem_range_self j)))
  intro x hx
  obtain ⟨i,hi,xi⟩ := earlier_bound pos l hx
  exact ⟨a i hi _ (Or.inl (Or.inr (mem_image_of_mem _ xi))),
    fun j => a i hi _ (Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ xi⟩))⟩

end
end Moore.PathFamily.Seal
