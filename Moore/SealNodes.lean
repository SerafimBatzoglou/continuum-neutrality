import Moore.PathLayers

/-!
# Coherent countable levels

A history is one branch of the indexing construction, strictly
below the new level. We add a level with exactly the specified
projections and at each successor append all finite ordinal labels.
-/

namespace Moore.PathFamily.Seal
open Branches Ordinal Set
open scoped Classical
noncomputable section

abbrev N := Seg Level
abbrev Line := Level → Set N
abbrev Row := Seg Bool → Set N
abbrev Grid := Level → Row

def line (G : Grid) (p : Path) : Line := fun i => G i (seg p i)

def Limit (δ : Level) : Prop :=
  nat 0 < δ ∧ ∀ i < δ, ∃ j, i < j ∧ j < δ

def prior (δ : Level) (r : Line) : Set N := {x | ∃ i < δ, x ∈ r i}

def Projects (r : Line) (i : Level) (s : Set N) : Prop :=
  ∀ x : N, x ∈ r i ↔ x.1 = i ∧ ∃ y ∈ s, Initial x y

structure History (δ : Level) (r : Line) : Prop where
  root : nat 0 < δ → (r (nat 0)).Nonempty
  count : ∀ i < δ, (r i).Countable
  ht : ∀ i < δ, ∀ x ∈ r i, x.1 = i
  proj : ∀ i j, i < j → j < δ → Projects r i (r j)

structure Top (δ : Level) (r : Line) (s : Set N) : Prop where
  count : s.Countable
  ht : ∀ x ∈ s, x.1 = δ
  root : δ = nat 0 → s.Nonempty
  proj : ∀ i < δ, Projects r i s
  split : ∀ i, Next i δ → ∀ x ∈ r i, ∀ n : ℕ,
    ∃ y ∈ s, Initial x y ∧ ∃ h : i < y.1, y.2 ⟨i,h⟩ = nat n

variable {δ i j : Level} {x y z : N} {r : Line} {s : Set N}

theorem low (i : Level) : nat 0 ≤ i := by
  apply ToType.mk.symm.le_iff_le.mp
  rw [nat,OrderIso.symm_apply_apply]
  exact show ((0 : ℕ) : Ordinal.{0}) ≤ i.toOrd.val by simp

theorem Limit.no (h : Limit δ) (e : Next i δ) : False := by
  obtain ⟨j,l,m⟩ := h.2 i e.1
  exact m.not_ge (e.2 _ l)

theorem Limit.of_no (pos : δ ≠ nat 0) (h : ¬∃ i, Next i δ) : Limit δ :=
  ⟨(low _).lt_of_ne pos.symm,fun i hi => by
    by_contra! bad
    exact h ⟨i,hi,bad⟩⟩

theorem middle (h : Initial x z) (k : Initial y z) (le : x.1 ≤ y.1) : Initial x y :=
  ⟨le,fun a ha ka => (h.2 a ha (ka.trans_le k.1)).trans (k.2 a ka (ka.trans_le k.1)).symm⟩

namespace History
variable (H : History δ r)
include H

theorem small : (prior δ r).Countable := by
  have eq : prior δ r = ⋃ i ∈ Iio δ, r i := by
    ext x
    simp [prior]
  rw [eq]
  exact (initial_countable δ).biUnion H.count

theorem before (m : x ∈ prior δ r) : x.1 < δ := by
  obtain ⟨i,l,hi⟩ := m
  exact (H.ht i l _ hi).trans_lt l

theorem raise (m : x ∈ prior δ r) (lo : x.1 < i) (lt : i < δ) :
    ∃ y ∈ r i, Initial x y := by
  obtain ⟨j,hj,m⟩ := m
  exact ((H.proj j i ((H.ht j hj _ m).symm.trans_lt lo) lt x).mp m).2

theorem lower (m : y ∈ prior δ r) (xy : Initial x y) : x ∈ r x.1 := by
  obtain ⟨i,l,mi⟩ := m
  have e := H.ht i l _ mi
  rcases xy.1.eq_or_lt with eq|lt
  · obtain rfl := xy.unique (Initial.refl _) eq
    rwa [e]
  exact (H.proj _ _ (lt.trans_eq e) l _).mpr ⟨rfl,y,mi,xy⟩

end History

theorem Top.congr {r' : Line} (h : Top δ r s) (e : ∀ i < δ, r i = r' i) :
    Top δ r' s where
  count := h.count
  ht := h.ht
  root := h.root
  proj := fun i l x => by rw [← e i l]; exact h.proj i l x
  split := fun i n x m => h.split i n x ((e i n.1).ge m)

theorem empty_level (r : Line) : Top (nat 0) r {⟨nat 0,fun _ => nat 0⟩} where
  count := countable_singleton _
  ht := by rintro x rfl; rfl
  root := fun _ => singleton_nonempty _
  proj := fun i l => ((low i).not_gt l).elim
  split := fun i h => ((low i).not_gt h.1).elim

def append (δ : Level) (x : N) (n : ℕ) : N :=
  ⟨δ,fun j => if h : j.val < x.1 then x.2 ⟨j.val,h⟩ else nat n⟩

theorem into_append (le : x.1 ≤ δ) (n : ℕ) : Initial x (append δ x n) :=
  ⟨le,fun j hj _ => by simp [append,hj]⟩

theorem last_append (e : x.1 = i) (h : i < δ) (n : ℕ) :
    (append δ x n).2 ⟨i,h⟩ = nat n :=
  dite_eq_right (by rw [e]; exact lt_irrefl _)

def successors (δ : Level) (s : Set N) : Set N := ⋃ n, (fun x => append δ x n) '' s

theorem successor_level (H : History δ r) (n : Next i δ) :
    Top δ r (successors δ (r i)) := by
  have project (j : Level) (l : j < δ) : j ≤ i :=
    le_of_not_gt (fun u => l.not_ge (n.2 j u))
  have ext (x) (hx : x ∈ r i) (b : ℕ) : Initial x (append δ x b) :=
    into_append ((H.ht _ n.1 _ hx).le.trans n.1.le) b
  refine ⟨countable_iUnion (fun _ => (H.count _ n.1).image _),?_,?_,?_,?_⟩
  · intro y m
    obtain ⟨_,x,_,rfl⟩ := mem_iUnion.mp m
    rfl
  · intro eq
    exact ((low i).not_gt (n.1.trans_eq eq)).elim
  · intro j l x
    constructor
    · intro m
      have e := H.ht _ l _ m
      refine ⟨e,?_⟩
      have ex : ∃ y ∈ r i, Initial x y := by
        rcases (project j l).eq_or_lt with rfl|lt
        · exact ⟨x,m,Initial.refl _⟩
        exact ((H.proj _ _ lt n.1 _).mp m).2
      obtain ⟨y,my,xy⟩ := ex
      exact ⟨_,mem_iUnion.mpr ⟨0,y,my,rfl⟩,xy.trans (ext y my 0)⟩
    rintro ⟨e,y,m,xy⟩
    obtain ⟨b,z,mz,rfl⟩ := mem_iUnion.mp m
    have xz := middle xy (ext _ mz b)
      (e.le.trans ((project j l).trans_eq (H.ht _ n.1 _ mz).symm))
    exact e ▸ H.lower ⟨i,n.1,mz⟩ xz
  intro j hj x m b
  obtain rfl := (project j hj.1).antisymm (le_of_not_gt fun l => n.1.not_ge (hj.2 i l))
  exact ⟨_,mem_iUnion.mpr ⟨b,x,m,rfl⟩,ext _ m b,n.1,last_append (H.ht _ n.1 _ m) n.1 b⟩

end
end Moore.PathFamily.Seal

