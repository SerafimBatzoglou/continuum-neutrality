import PaperII.HighPathDemand

/-!
# Compact envelopes of ladder families

For each row and budget, give a finite menu of values at every
position and a position witnessing uniform reach for each lower
ordinal. One may enlarge a family by allowing every ladder consistent
with this information. The four rows used in a test are treated
simultaneously. Each test has finite evidence, and the schedules may
name all the menus, positions and words independently.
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

theorem aux (i : I) : ∃ f : ℕ → I, ∀ j < i, ∃ n, f n = j := by
  obtain ⟨f,k⟩ := (Branches.segment_countable i).exists_eq_range ⟨i,le_refl i⟩
  exact ⟨f,fun j h => mem_range.mp (show j ∈ range f by rw [← k]; exact h.le)⟩

def lower (i : I) := (aux i).choose

theorem covers {η : O} (h : η < ω₁) (ξ : O) (k : ξ < η) :
    ∃ n, (lower (Check.index η) n).toOrd.val = ξ := by
  have l : Check.index ξ < Check.index η := by
    apply (ToType.mk.symm.lt_iff_lt).mp
    change (Check.index ξ).toOrd.val < (Check.index η).toOrd.val
    rw [Check.index_val (k.trans h),Check.index_val h]
    exact k
  obtain ⟨n,e⟩ := (aux _).choose_spec _ l
  exact ⟨n,by rw [lower,e,Check.index_val (k.trans h)]⟩

abbrev Column := Finset I × ℕ
abbrev Raw := I → ℕ → I

def ladder (f : Raw) : LadderTable := fun η k => (f (Check.index η) k).toOrd.val

def meets (f : Raw) (η : O) (k : ℕ) (v : Column) :=
  f (Check.index η) k ∈ v.1 ∧
  ((lower (Check.index η) k).toOrd.val < η →
    (lower (Check.index η) k).toOrd.val ≤ ladder f η v.2)

structure Book (P : Type) [Preorder P] where
  col : I → ℕ → ℕ → Mix.Name P Column
  bit : I → ℕ → Mix.Name P Bool

variable (T : Book P)

def fits (p : P) (n j : ℕ) (η : O) (f : Raw) :=
  LadderAt (ladder f) η ∧ ∃ m ≤ n, ∀ k < j, ∀ v,
    ((T.col (Check.index η) m k).val v).atCond p → meets f η k v

def rows (_K : Cuts a b c) (Y : Set c.ToType) : Set O :=
  {otp Y ω₁,otp Y a,otp Y b,otp Y c}

def admits (K : Cuts a b c) (Y : Set c.ToType) (p : P) (n j : ℕ) (f : Raw) :=
  ∀ η ∈ rows K Y, fits T p n j η f

def chooses (Y : Set c.ToType) (p : P) (j : ℕ) (w : Word) :=
  ∀ k < j, ∀ x, ((T.bit (Check.index (otp Y ω₁)) k).val x).atCond p → w k = x

def test (K : Cuts a b c) (Y : Set c.ToType) (n : ℕ) (Z : Set c.ToType) (p : P) :=
  ∃ j, ∀ f, admits T K Y p n j f → ∀ w, chooses T Y p j w → Pass (ladder f) a b K.mu Z Y w

theorem monotone {Z : Set c.ToType} (l : q ≤ p) (h : m ≤ n)
    (t : test T K Y n Z p) : test T K Y m Z q := by
  obtain ⟨j,b⟩ := t
  refine ⟨j,?_⟩
  intro f d w e
  apply b f _ w (fun k z x o => e k z x (Value.down _ l o))
  intro η r
  obtain ⟨g,u,v,o⟩ := d η r
  exact ⟨g,u,v.trans h,fun k z x i => o k z x (Value.down _ l i)⟩

theorem few (K : Cuts a b c) (Y : Set c.ToType) : (rows K Y).Finite := by
  unfold rows
  exact (((finite_singleton _).insert _).insert _).insert _

theorem small (y : Shape Y) {η : O} (h : η ∈ rows K Y) : η < ω₁ := by
  rcases h with rfl|rfl|rfl|h
  · exact count_otp y.small _
  · exact count_otp y.small _
  · exact count_otp y.small _
  rw [mem_singleton_iff] at h
  rw [h]
  exact count_otp y.small _

def decisions (K : Cuts a b c) (Y : Set c.ToType) : Set (Set P) :=
  (⋃ η ∈ rows K Y, ⋃ m : ℕ, range (fun k =>
    {p | ∃ x, ((T.col (Check.index η) m k).val x).atCond p})) ∪
  range fun k => {p | ∃ x, ((T.bit (Check.index (otp Y ω₁)) k).val x).atCond p}

theorem countable (K : Cuts a b c) (Y : Set c.ToType) :
    (decisions T K Y).Countable :=
  ((few K Y).countable.biUnion fun _ _ =>
    countable_iUnion fun _ => countable_range _).union (countable_range _)

theorem dense (K : Cuts a b c) (Y : Set c.ToType) (p : P) :
    ∀ E ∈ decisions T K Y, DenseFrom p E := by
  rintro E (h|⟨k,rfl⟩) q _
  · obtain ⟨η,h⟩ := mem_iUnion.mp h
    obtain ⟨_,h⟩ := mem_iUnion.mp h
    obtain ⟨m,h⟩ := mem_iUnion.mp h
    obtain ⟨k,rfl⟩ := mem_range.mp h
    exact (T.col (Check.index η) m k).total q
  exact (T.bit (Check.index (otp Y ω₁)) k).total q

variable {D : Set (Set P)} {z : Approx p D}

structure Diary (K : Cuts a b c) (Y : Set c.ToType) (z : Approx p D) where
  v : O → ℕ → ℕ → Column
  w : Word
  val : ∀ η ∈ rows K Y, ∀ m k, ∃ j, ((T.col (Check.index η) m k).val
    (v η m k)).atCond (z.point j)
  word : ∀ k, ∃ j, ((T.bit (Check.index (otp Y ω₁)) k).val (w k)).atCond (z.point j)

theorem diary (h : decisions T K Y ⊆ D) (z : Approx p D) :
    Nonempty (Diary T K Y z) := by
  have val (η : O) (m k : ℕ) : ∃ v, η ∈ rows K Y →
      ∃ j, ((T.col (Check.index η) m k).val v).atCond (z.point j) := by
    by_cases l : η ∈ rows K Y
    · obtain ⟨j,v,i⟩ := z.meets _ (h (.inl
        (mem_iUnion.mpr ⟨η,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨m,mem_range_self k⟩⟩⟩)))
      exact ⟨v,fun _ => ⟨j,i⟩⟩
    exact ⟨(∅,0),fun o => (l o).elim⟩
  have word (k : ℕ) : ∃ w, ∃ j, ((T.bit (Check.index (otp Y ω₁)) k).val w).atCond
      (z.point j) := by
    obtain ⟨j,v,i⟩ := z.meets _ (h (.inr (mem_range_self k)))
    exact ⟨v,j,i⟩
  choose v V using val
  choose w W using word
  exact ⟨⟨v,w,fun η r m k => V η m k r,W⟩⟩

variable {T} (d : Diary T K Y z)

def Possible (n : ℕ) (f : Raw) :=
  ∀ η ∈ rows K Y, LadderAt (ladder f) η ∧ ∃ m ≤ n, ∀ k, meets f η k (d.v η m k)

def pool (n : ℕ) (η : O) (k : ℕ) : Set I :=
  ⋃ m ∈ Set.Iic n, ↑(d.v η m k).1

theorem pool_finite (n : ℕ) (η : O) (k : ℕ) : (pool d n η k).Finite :=
  (Set.finite_Iic n).biUnion fun m _ => (d.v η m k).1.finite_toSet

theorem row (n : ℕ) (y : Shape Y) (η : O) (r : η ∈ rows K Y) :
    Row (fun i : {f // Possible d n f} => ladder i.val) η := by
  refine ⟨fun i => (i.property η r).1,?_,?_⟩
  · intro k
    refine ((pool_finite d n η k).image fun i => i.toOrd.val).subset ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨m,l,e⟩ := (i.property η r).2
    exact ⟨_,mem_iUnion₂.mpr ⟨m,l,(e k).1⟩,rfl⟩
  intro ξ l
  obtain ⟨k,v⟩ := covers (small y r) ξ l
  obtain ⟨N,b⟩ := ((Set.finite_Iic n).image fun m => (d.v η m k).2).bddAbove
  refine ⟨N,?_⟩
  intro i
  obtain ⟨m,h,e⟩ := (i.property η r).2
  rw [← v] at l ⊢
  exact ((e k).2 l).trans ((i.property η r).1.1.monotone (b (mem_image_of_mem _ h)))

theorem family (n : ℕ) (y : Shape Y) :
    Family (fun i : {f // Possible d n f} => ladder i.val) a b Y :=
  ⟨row d n y _ (by simp [rows]),row d n y _ (by simp [rows]),
    row d n y _ (by simp [rows]),row d n y _ (by simp [rows])⟩


end Menu

end NamedGame

end
end PaperII.HighPath
