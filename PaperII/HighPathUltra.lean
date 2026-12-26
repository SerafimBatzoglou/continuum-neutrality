import PaperII.HighPathMenu

/-!
# Taking limits of finite tests

An ultrafilter extending the cofinite filter chooses one budget for
each of the four rows. Every finite coordinate stabilizes on a member
of that ultrafilter, and uniform reach prevents loss of cofinality.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}
open Neutral.Long
namespace Menu
variable {n m j : ℕ}

variable {D : Set (Set P)} {z : Approx p D} {T : Book P} (d : Diary T K Y z)
open Filter

def U : Ultrafilter ℕ := Ultrafilter.of atTop

theorem later (n : ℕ) : ∀ᶠ j in (U : Filter ℕ), n < j :=
  (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le _)

theorem pick {α : Type} (s : Set α) (h : s.Finite) (e : ℕ → α → Prop)
    (l : ∀ᶠ j in (U : Filter ℕ), ∃ i ∈ s, e j i) :
    ∃ i ∈ s, ∀ᶠ j in (U : Filter ℕ), e j i := by
  by_contra! w
  have o : ∀ᶠ j in (U : Filter ℕ), ∀ i ∈ s, ¬ e j i := by
    rw [h.eventually_all]
    intro i r
    exact w i r
  obtain ⟨j,⟨i,r,b⟩,k⟩ := (l.and o).exists
  exact k i r b

variable {A : ℕ → Raw}

def budget (A : ℕ → Raw) (η : O) (j m : ℕ) (z : Approx p D) (T : Book P) :=
  ∀ k < j, ∀ v, ((T.col (Check.index η) m k).val v).atCond (z.point j) → meets (A j) η k v

theorem bounds (h : ∀ j, admits T K Y (z.point j) n j (A j)) {η : O}
    (r : η ∈ rows K Y) : ∃ m ≤ n, ∀ k, ∀ᶠ j in (U : Filter ℕ),
      meets (A j) η k (d.v η m k) := by
  obtain ⟨m,t,l⟩ := pick (Set.Iic n) (finite_Iic n)
    (fun j m => budget A η j m z T) (Eventually.of_forall fun j => (h j η r).2)
  refine ⟨m,t,?_⟩
  intro k
  obtain ⟨i,v⟩ := d.val η r m k
  filter_upwards [l,later k,later i] with j b e f
  exact b k e _ (Value.down _ (z.down f.le) v)

include d in
theorem limit (h : ∀ j, admits T K Y (z.point j) n j (A j)) :
    ∃ f : Raw, ∀ η ∈ rows K Y, ∀ k, ∀ᶠ j in (U : Filter ℕ),
      A j (Check.index η) k = f (Check.index η) k := by
  have val (i : I) (k : ℕ) : ∃ v, (∃ η ∈ rows K Y, Check.index η = i) →
      ∀ᶠ j in (U : Filter ℕ), A j i k = v := by
    by_cases e : ∃ η ∈ rows K Y, Check.index η = i
    · obtain ⟨η,r,rfl⟩ := e
      obtain ⟨m,_,l⟩ := bounds d h r
      obtain ⟨v,_,b⟩ := pick _ (d.v η m k).1.finite_toSet
        (fun j x => A j (Check.index η) k = x) ((l k).mono fun j t => ⟨_,t.1,rfl⟩)
      exact ⟨v,fun _ => b⟩
    exact ⟨i,fun o => (e o).elim⟩
  choose f F using val
  exact ⟨f,fun η r k => F _ k ⟨η,r,rfl⟩⟩

theorem possible_limit (y : Shape Y)
    (h : ∀ j, admits T K Y (z.point j) n j (A j)) :
    ∃ f : Raw, Possible d n f ∧ ∀ η ∈ rows K Y, ∀ k, ∀ᶠ j in (U : Filter ℕ),
      ladder (A j) η k = ladder f η k := by
  obtain ⟨f,e⟩ := limit d h
  have conv (η) (r : η ∈ rows K Y) (k) :
      ∀ᶠ j in (U : Filter ℕ), ladder (A j) η k = ladder f η k := by
    filter_upwards [e η r k] with j l
    rw [ladder,ladder,l]
  refine ⟨f,?_,conv⟩
  intro η r
  obtain ⟨m,t,l⟩ := bounds d h r
  have b (k : ℕ) : meets f η k (d.v η m k) := by
    obtain ⟨j,h₁,h₂,h₃⟩ := ((l k).and ((e η r k).and (conv η r (d.v η m k).2))).exists
    unfold meets at *
    rwa [h₂,h₃] at h₁
  refine ⟨⟨?_,?_,?_⟩,m,t,b⟩
  · intro i j o
    obtain ⟨k,a,b⟩ := ((conv η r i).and (conv η r j)).exists
    rw [← a,← b]
    exact (h k η r).1.1 o
  · intro i
    obtain ⟨k,v⟩ := (conv η r i).exists
    rw [← v]
    exact (h k η r).1.2.1 i
  intro ξ o
  obtain ⟨k,v⟩ := covers (small y r) ξ o
  rw [← v] at o ⊢
  exact ⟨_,(b k).2 o⟩

theorem word_limit {w : ℕ → Word} (h : ∀ j, chooses T Y (z.point j) j (w j))
    (k : ℕ) : ∀ᶠ j in (U : Filter ℕ), w j k = d.w k := by
  obtain ⟨i,v⟩ := d.word k
  filter_upwards [later k,later i] with j l e
  exact h j k l _ (Value.down _ (z.down e.le) v)

end Menu

end NamedGame

end
end PaperII.HighPath
