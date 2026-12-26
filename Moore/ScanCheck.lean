import Moore.Projection

/-!
# Natural-number checks for a finite oscillation output

The bounded predicates in this file use natural-number quantifiers and
quantifiers over I (the countable ordinals). The only extra witness for an
output bit is a numbering whose values at arguments below k list exactly
the previously occupied components. The total function can be a slice of
one existential relation on a product.
-/
namespace Moore.Reading.Check
open Ordinal Set
open scoped Classical

/-- P is a relation between a countable ordinal, a natural number, and a
countable ordinal. A ladder value too large to belong to I simply has no
strict upper bound in I. -/
abbrev Table := I → ℕ → I → Prop
def table (C : LadderTable) : Table := fun d n r => C d.toOrd.val n < r.toOrd.val

def Ladder (P : Table) (d : I) : Prop :=
  (∀ k, P d k d) ∧ (∀ i j : ℕ, i < j → ∃ r : I, P d i r ∧ ¬P d j r) ∧
  ∀ r : I, r < d → ∃ k, ¬P d k r

def Height (P : Table) (d r : I) (n : ℕ) : Prop :=
  (¬P d n r ∧ ∀ k < n, P d k r) ∨ (n = 0 ∧ ∀ k, P d k r)

theorem ladder_iff {C : LadderTable} {d : I} :
    Ladder (table C) d ↔ LadderAt C d.toOrd.val := by
  unfold Ladder table LadderAt
  constructor
  · rintro ⟨hu,hs,hc⟩
    refine ⟨?_,hu,?_⟩
    · intro i j hij
      obtain ⟨r,hi,hj⟩ := hs i j hij
      exact hi.trans_le (le_of_not_gt hj)
    · intro γ hγ
      let r : I := ToType.mk ⟨γ,hγ.trans d.toOrd.property⟩
      have he : r.toOrd.val = γ := by simp [r,ToType.toOrd]
      have hr : r < d := ToType.mk.symm.lt_iff_lt.mp (he.trans_lt hγ)
      obtain ⟨k,hk⟩ := hc r hr
      exact ⟨k,he.symm.trans_le (le_of_not_gt hk)⟩
  · rintro ⟨hs,hu,hc⟩
    refine ⟨hu,?_,?_⟩
    · intro i j hij
      let r : I := ToType.mk ⟨_,(hu j).trans d.toOrd.property⟩
      have he : r.toOrd.val = C d.toOrd.val j := by simp [r,ToType.toOrd]
      exact ⟨r,(hs hij).trans_eq he.symm,not_lt_of_ge he.le⟩
    · intro r hr
      obtain ⟨k,hk⟩ := hc r.toOrd.val (ToType.mk.symm.strictMono hr)
      exact ⟨k,not_lt_of_ge hk⟩

theorem height_iff {C : LadderTable} {d r : I} {n : ℕ} :
    Height (table C) d r n ↔ height (C d.toOrd.val) r.toOrd.val = n := by
  unfold Height table height
  split
  next h =>
    rw [Nat.find_eq_iff]
    constructor
    · rintro (⟨h1,h2⟩|⟨_,h3⟩)
      · exact ⟨le_of_not_gt h1,fun k hk => (h2 k hk).not_ge⟩
      · obtain ⟨k,hk⟩ := h
        exact (hk.not_gt (h3 k)).elim
    · rintro ⟨h1,h2⟩
      exact Or.inl ⟨not_lt_of_ge h1,fun k hk => lt_of_not_ge (h2 k hk)⟩
  next h =>
    have hlt (k) := lt_of_not_ge fun h' => h ⟨k,h'⟩
    exact ⟨fun h => h.elim (fun h => (h.1 (hlt _)).elim) (fun h => h.1.symm),
      fun eq => Or.inr ⟨eq.symm,hlt⟩⟩

/-- Numbering the occupied starts below s by distinct indices below k. -/
def Numbering (x y z : Set ℕ) (s k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < k, f i < s ∧ Scan.Occupied x y z (f i)) ∧
  (∀ i < k, ∀ j < k, f i = f j → i = j) ∧
  ∀ p < s, Scan.Occupied x y z p → ∃ i < k, f i = p

def First (x w : Set ℕ) (s p : ℕ) : Prop :=
  Scan.Hit x w s p ∧ ∀ j < p, ¬Scan.Hit x w s j

/-- All the quantifiers in Bit, including those in Hit and Occupied,
range over the natural numbers. -/
def Bit (x y z : Set ℕ) (k : ℕ) (b : Bool) (f : ℕ → ℕ) : Prop :=
  ∃ s p q, (s = 0 ∨ s - 1 ∈ x) ∧ First x y s p ∧ First x z s q ∧
    Numbering x y z s k f ∧ (q < p ↔ b = true)

variable {x y z : Set ℕ} {s k : ℕ} {b : Bool}

private theorem mem_prior {p : ℕ} :
    p ∈ Scan.prior x y z s ↔ p < s ∧ Scan.Occupied x y z p := by
  simp [Scan.prior]

theorem numbering_iff :
    (∃ f, Numbering x y z s k f) ↔ (Scan.prior x y z s).card = k := by
  constructor
  · rintro ⟨f,h1,h2,h3⟩
    have eq : Scan.prior x y z s = (Finset.range k).image f := by
      ext p
      rw [mem_prior,Finset.mem_image]
      constructor
      · rintro ⟨hp,ho⟩
        obtain ⟨i,hi,rfl⟩ := h3 p hp ho
        exact ⟨i,Finset.mem_range.mpr hi,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact h1 i (Finset.mem_range.mp hi)
    rw [eq,Finset.card_image_of_injOn,Finset.card_range]
    exact fun i hi j hj => h2 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  · intro h
    let e := (Finset.equivFinOfCardEq h).symm
    let f (i : ℕ) := if hi : i < k then (e ⟨i,hi⟩).val else 0
    refine ⟨f,?_,?_,?_⟩
    · intro i hi
      rw [show f i = (e ⟨i,hi⟩).val from dite_eq_left hi]
      exact mem_prior.mp (e ⟨i,hi⟩).property
    · intro i hi j hj he
      simp only [f,dite_eq_left hi,dite_eq_left hj] at he
      exact congrArg Fin.val (e.injective (Subtype.ext he))
    · intro p hp ho
      let t : Scan.prior x y z s := ⟨p,mem_prior.mpr ⟨hp,ho⟩⟩
      refine ⟨(e.symm t).val,(e.symm t).isLt,?_⟩
      simp [f,t]

theorem bit_iff :
    (∃ f, Bit x y z k b f) ↔ Scan.read x y z k = some b := by
  constructor
  · rintro ⟨f,s,p,q,h0,hp,hq,hnum,he⟩
    have ho : Scan.Occupied x y z s := ⟨h0,⟨p,hp.1⟩,⟨q,hq.1⟩⟩
    have h := Scan.read_at ho
    rw [numbering_iff.mp ⟨f,hnum⟩,(Nat.find_eq_iff ho.2.1).mpr hp,
      (Nat.find_eq_iff ho.2.2).mpr hq] at h
    simpa [he] using h
  · intro h
    unfold Scan.read at h
    split at h
    next hw =>
      let s := Nat.find hw
      have ho : Scan.Occupied x y z s := (Nat.find_spec hw).1
      obtain ⟨f,hf⟩ := numbering_iff.mpr (Nat.find_spec hw).2
      refine ⟨f,s,Nat.find ho.2.1,Nat.find ho.2.2,ho.1,
        (Nat.find_eq_iff ho.2.1).mp rfl,(Nat.find_eq_iff ho.2.2).mp rfl,hf,?_⟩
      have eq : decide (Nat.find ho.2.2 < Nat.find ho.2.1) = b := Option.some.inj h
      rw [← eq,decide_eq_true_eq]
    next => contradiction

end Moore.Reading.Check
