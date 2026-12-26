import Moore.Reading
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite guards for the concrete oscillation check

Each strictly bounded lower projection realizes finitely many heights. Retaining
one representative of each height, and all ladder points below the lower μ-cut,
preserves every oscillation bit and its cutoff at intermediate nodes.
-/
namespace Moore.Reading

open Ordinal

variable {a b c : Ordinal.{0}} {X Y Z : Set c.ToType} {C : LadderTable}

private theorem otp_mono_cut {p q : Ordinal.{0}} (hpq : p ≤ q) :
    otp Y p ≤ otp Y q :=
  type_mono (fun _ h => ⟨h.1,h.2.trans_le hpq⟩ : proj Y p ⊆ proj Y q)

/-- A witness to the strict supremum inequality at the given cut. -/
def CutBound (X Y : Set c.ToType) (a : Ordinal.{0}) : Prop :=
  ∃ y ∈ proj Y a, ∀ x ∈ proj X a, x.toOrd.val < y.toOrd.val

theorem rank_lt {y : c.ToType} (hy : y ∈ proj Y a) :
    otp Y y.toOrd.val < otp Y a := by
  let t : proj Y a := ⟨y,hy⟩
  apply lt_of_le_of_lt _ (typein_lt_type LT.lt t)
  unfold otp
  rw [← type_Iio_lt, type_le_iff']
  let f : ↥(proj Y y.toOrd.val) → Set.Iio t := fun x =>
    ⟨⟨x.val, x.property.1, x.property.2.trans hy.2⟩,
      (ToType.mk.symm.lt_iff_lt).mp x.property.2⟩
  have hi : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun p => p.val.val) h)
  exact ⟨⟨⟨f,hi⟩, Iff.rfl⟩⟩

theorem attained_finite (h : CutBound X Y a) (hl : LadderAt C (otp Y a)) (n : ℕ) :
    (imageHeights C X Y a n).Finite := by
  obtain ⟨y,hy,hxy⟩ := h
  obtain ⟨k,hk⟩ := hl.2.2 _ (rank_lt hy)
  apply (Set.finite_lt_nat (k+1)).subset
  rintro m ⟨-,x,hx,rfl⟩
  have hxk := (otp_mono_cut (Y := Y) (hxy x hx).le).trans hk
  exact Nat.lt_succ_of_le ((lt_height_iff hl.1.monotone ⟨k,hxk⟩ k).not.mpr
    (not_lt_of_ge hxk) |> le_of_not_gt)

theorem guard_cut (h : CutBound X Y a) (hl : LadderAt C (otp Y a)) (n : ℕ) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ X ∧
      ∀ Z, g ⊆ Z → Z ⊆ X → imageHeights C Z Y a n = imageHeights C X Y a n := by
  let H := imageHeights C X Y a n
  let _ : Finite H := (attained_finite h hl n).to_subtype
  have he : ∀ m : H, ∃ x ∈ proj X a, height (C (otp Y a)) (otp Y x.toOrd.val) = m.val :=
    fun m => m.property.2
  choose p hp heq using he
  refine ⟨Set.range p, Set.finite_range p, ?_, ?_⟩
  · rintro x ⟨m,rfl⟩
    exact (hp m).1
  intro Z hsub hz
  apply Set.Subset.antisymm
  · rintro m ⟨hm,x,hx,hval⟩
    exact ⟨hm,x,⟨hz hx.1,hx.2⟩,hval⟩
  · intro m hm
    let i : H := ⟨m,hm⟩
    exact ⟨hm.1,p i,⟨hsub ⟨i,rfl⟩,(hp i).2⟩,heq i⟩

/-- Retaining all the ladder points below the earlier ordinal fixes the cutoff. -/
theorem guard_mu (hc : ω₁ < c) (hx : InitialMu X) (hy : InitialMu Y)
    (hxy : otp X ω₁ < otp Y ω₁) (hl : LadderAt C (otp Y ω₁)) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ X ∧
      ∀ Z, InitialMu Z → g ⊆ Z → Z ⊆ X →
        height (C (otp Y ω₁)) (otp Z ω₁) = height (C (otp Y ω₁)) (otp X ω₁) := by
  let D := oscillation C 0 0 c hc
  let n := height (C (otp Y ω₁)) (otp X ω₁)
  have hmem (k : ℕ) : D.ladder Y k ∈ X ↔ k < n :=
    (ladder_mem hx hy hl k).trans (lt_height_iff hl.1.monotone (hl.2.2 _ hxy) k).symm
  refine ⟨D.ladder Y '' {k | k < n}, (Set.finite_lt_nat n).image _, ?_, ?_⟩
  · rintro x ⟨k,hk,rfl⟩
    exact (hmem k).mpr hk
  intro Z hz hg hzx
  have hsub : proj Z ω₁ ⊆ proj X ω₁ := fun _ h => ⟨hzx h.1,h.2⟩
  have hzy : otp Z ω₁ < otp Y ω₁ := lt_of_le_of_lt (type_mono hsub) hxy
  have hzmem (k : ℕ) : D.ladder Y k ∈ Z ↔ k < height (C (otp Y ω₁)) (otp Z ω₁) :=
    (ladder_mem hz hy hl k).trans (lt_height_iff hl.1.monotone (hl.2.2 _ hzy) k).symm
  apply le_antisymm
  · exact le_of_not_gt fun h => (lt_irrefl n) ((hmem _).mp (hzx ((hzmem _).mpr h)))
  · exact le_of_not_gt fun h => (lt_irrefl _) ((hzmem _).mp (hg ⟨_,h,rfl⟩))

/-- Shape and ladder hypotheses for one pair of nodes of a chain. -/
structure PairOK (C : LadderTable) (a b : Ordinal.{0}) (X Y : Set c.ToType) : Prop where
  earlier : InitialMu X
  later : InitialMu Y
  below : otp X ω₁ < otp Y ω₁
  ladder : LadderAt C (otp Y ω₁)
  first : CutBound X Y a
  second : CutBound X Y b
  third : CutBound X Y c
  firstL : LadderAt C (otp Y a)
  secondL : LadderAt C (otp Y b)
  thirdL : LadderAt C (otp Y c)

def Pass (C : LadderTable) (a b : Ordinal.{0}) (hc : ω₁ < c) (X Y : Set c.ToType)
    (u : ℕ → Bool) : Prop :=
  ∀ k < height (C (otp Y ω₁)) (otp X ω₁),
    (oscillation C a b c hc).output X Y k = some (u k)

/-- The exact test, including the number of checked bits, is preserved by every
intermediate lower node containing the displayed finite set. -/
theorem guard (hc : ω₁ < c) (h : PairOK C a b X Y) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ X ∧
      ∀ Z, InitialMu Z → g ⊆ Z → Z ⊆ X →
        ∀ u, Pass C a b hc Z Y u ↔ Pass C a b hc X Y u := by
  obtain ⟨g,fg,sg,hg⟩ := guard_mu hc h.earlier h.later h.below h.ladder
  let n := height (C (otp Y ω₁)) (otp X ω₁)
  obtain ⟨p,fp,sp,hp⟩ := guard_cut h.first h.firstL n
  obtain ⟨q,fq,sq,hq⟩ := guard_cut h.second h.secondL n
  obtain ⟨r,fr,sr,hr⟩ := guard_cut h.third h.thirdL n
  refine ⟨g ∪ p ∪ q ∪ r, ((fg.union fp).union fq).union fr,
    Set.union_subset (Set.union_subset (Set.union_subset sg sp) sq) sr, ?_⟩
  intro Z hz hs hzx u
  obtain ⟨hs,sr'⟩ := Set.union_subset_iff.mp hs
  obtain ⟨hs,sq'⟩ := Set.union_subset_iff.mp hs
  obtain ⟨sg',sp'⟩ := Set.union_subset_iff.mp hs
  simp only [Pass, oscillation, hg Z hz sg' hzx, hp Z sp' hzx, hq Z sq' hzx, hr Z sr' hzx, n]

/-- The same finite guard can simultaneously serve all tests from an arbitrary
finite family of external labels and upper nodes at one level. -/
theorem finite_guards {ι : Type*} [Finite ι] (hc : ω₁ < c)
    (D : ι → LadderTable) (upper : ι → Set c.ToType)
    (h : ∀ i, PairOK (D i) a b X (upper i)) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ X ∧
      ∀ Z, InitialMu Z → g ⊆ Z → Z ⊆ X →
        ∀ i u, Pass (D i) a b hc Z (upper i) u ↔ Pass (D i) a b hc X (upper i) u := by
  choose g hfin hsub heq using fun i => guard hc (h i)
  refine ⟨⋃ i, g i, Set.finite_iUnion hfin, Set.iUnion_subset hsub, ?_⟩
  intro Z hz hs hzx i
  exact heq i Z hz ((Set.subset_iUnion g i).trans hs) hzx

/-! ## From separated rounds to an exact initial segment of the oscillation -/
namespace Scan

open Classical

/-- Numerical separation after the cutoff. Each round has an x point in
[left,mid], followed by all its y and z points in (mid,high], free of x.
No restrictions on other x points are necessary. -/
structure Rounds (x y z : Set ℕ) (N : ℕ) (u : ℕ → Bool) where
  left : ℕ → ℕ
  mid : ℕ → ℕ
  high : ℕ → ℕ
  sep : ∀ i < N, ∀ j < N, i < j → high i < left j
  xhit : ∀ i < N, ∃ k ∈ x, left i ≤ k ∧ k ≤ mid i
  noX : ∀ i < N, ∀ k, mid i < k → k ≤ high i → k ∉ x
  yhit : ∀ i < N, ∃ p ∈ y, mid i < p ∧ p ≤ high i
  zhit : ∀ i < N, ∃ q ∈ z, mid i < q ∧ q ≤ high i
  coverY : ∀ p ∈ y, ∃ i < N, mid i < p ∧ p ≤ high i
  coverZ : ∀ q ∈ z, ∃ i < N, mid i < q ∧ q ≤ high i
  order : ∀ i < N, ∀ p ∈ y, mid i < p → p ≤ high i →
    ∀ q ∈ z, mid i < q → q ≤ high i → decide (q < p) = u i

namespace Rounds

variable {x y z w : Set ℕ} {N i j s m : ℕ} {u : ℕ → Bool} (R : Rounds x y z N u)

private theorem free (i : ℕ) : ∃ s, ∀ j, s ≤ j → j ≤ R.mid i → j ∉ x :=
  ⟨R.mid i + 1, fun _ h k => by omega⟩

/-- One past the final separator up to mid, or zero when none exists. -/
noncomputable def start (i : ℕ) := Nat.find (R.free i)

theorem start_spec (hi : i < N) :
    R.left i < R.start i ∧ R.start i ≤ R.mid i + 1 ∧ R.start i - 1 ∈ x ∧
    ∀ j, R.start i ≤ j → j ≤ R.high i → j ∉ x := by
  have hf : ∀ j, R.start i ≤ j → j ≤ R.mid i → j ∉ x := Nat.find_spec (R.free i)
  obtain ⟨p,hp,hpl,hpm⟩ := R.xhit i hi
  have hlt : p < R.start i := lt_of_not_ge fun h => hf p h hpm hp
  refine ⟨hpl.trans_lt hlt, Nat.find_min' (R.free i) (fun _ h k => by omega), ?_, ?_⟩
  · by_contra he
    have hle : R.start i ≤ R.start i - 1 := by
      apply Nat.find_min' (R.free i)
      intro j hj hjm
      by_cases h : R.start i ≤ j
      · exact hf j h hjm
      · rwa [show j = R.start i - 1 by omega]
    omega
  · intro j hj hjh
    exact (le_or_gt j (R.mid i)).elim (hf j hj) fun h => R.noX i hi j h hjh

theorem hit (hi : i < N) (hw : m ∈ w) (hm : R.mid i < m) (hh : m ≤ R.high i) :
    Hit x w (R.start i) m :=
  ⟨(R.start_spec hi).2.1.trans hm, hw, fun j hj hjm =>
    (R.start_spec hi).2.2.2 j hj (hjm.trans hh)⟩

theorem occupied (hi : i < N) : Occupied x y z (R.start i) := by
  obtain ⟨p,hp,hpm,hph⟩ := R.yhit i hi
  obtain ⟨q,hq,hqm,hqh⟩ := R.zhit i hi
  exact ⟨Or.inr (R.start_spec hi).2.2.1,
    ⟨p,R.hit hi hp hpm hph⟩,⟨q,R.hit hi hq hqm hqh⟩⟩

theorem increasing (hi : i < N) (hj : j < N) (hij : i < j) :
    R.start i < R.start j := by
  obtain ⟨p,hp,hm,hh⟩ := R.yhit i hi
  exact ((R.hit hi hp hm hh).1.trans hh).trans_lt
    ((R.sep i hi j hj hij).trans (R.start_spec hj).1)

theorem start_inj (hi : i < N) (hj : j < N) (h : R.start i = R.start j) : i = j := by
  rcases lt_trichotomy i j with hlt|he|hlt
  · exact ((R.increasing hi hj hlt).ne h).elim
  · exact he
  · exact ((R.increasing hj hi hlt).ne h.symm).elim

/-- A hit determines its component uniquely. Thus every hit identifies one
of the displayed rounds, including the least hits used in the bit test. -/
theorem identify (hs : Occupied x y z s) (hw : Hit x w s m)
    (hcov : ∀ p ∈ w, ∃ i < N, R.mid i < p ∧ p ≤ R.high i) :
    ∃ i < N, R.start i = s ∧ R.mid i < m ∧ m ≤ R.high i := by
  obtain ⟨i,hi,hmi,hmh⟩ := hcov m hw.2.1
  have h := R.hit hi hw.2.1 hmi hmh
  refine ⟨i,hi,?_,hmi,hmh⟩
  have h1 := hw.1
  have h2 := h.1
  rcases lt_trichotomy (R.start i) s with hlt|he|hlt
  · rcases hs.1 with h0|hx
    · omega
    · exact (h.2.2 (s-1) (by omega) (by omega) hx).elim
  · exact he
  · exact (hw.2.2 (R.start i - 1) (by omega) (by omega)
      (R.start_spec hi).2.2.1).elim

theorem prior_card (hi : i < N) : (prior x y z (R.start i)).card = i := by
  have he : prior x y z (R.start i) = (Finset.range i).image R.start := by
    ext s
    simp only [prior, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt,hs⟩
      obtain ⟨m,hm⟩ := hs.2.1
      obtain ⟨j,hj,heq,-⟩ := R.identify hs hm R.coverY
      refine ⟨j,?_,heq⟩
      rcases lt_trichotomy j i with h|h|h
      · exact h
      · subst j
        exact (hlt.ne heq.symm).elim
      · exact (not_lt_of_gt (R.increasing hi hj h) (heq.trans_lt hlt)).elim
    · rintro ⟨j,hj,rfl⟩
      exact ⟨R.increasing (hj.trans hi) hi hj, R.occupied (hj.trans hi)⟩
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj k hk
  exact R.start_inj ((Finset.mem_range.mp hj).trans hi) ((Finset.mem_range.mp hk).trans hi)

include R in
theorem realize (hi : i < N) : read x y z i = some (u i) := by
  have hs := R.occupied hi
  have hread := read_at hs
  rw [R.prior_card hi] at hread
  rw [hread]
  have hy := Nat.find_spec hs.2.1
  have hz := Nat.find_spec hs.2.2
  obtain ⟨j,hj,hj',hjm,hjh⟩ := R.identify hs hy R.coverY
  obtain ⟨k,hk,hk',hkm,hkh⟩ := R.identify hs hz R.coverZ
  have ej := R.start_inj hj hi hj'
  have ek := R.start_inj hk hi hk'
  subst j k
  exact congrArg some (R.order i hi _ hy.2.1 hjm hjh _ hz.2.1 hkm hkh)

end Rounds
end Scan

/-- Simultaneous test for a family of unrelated ladders. The number of
separated rounds may be any common upper bound for the cutoffs. -/
theorem pass_of_rounds {ι : Type*} (hc : ω₁ < c) (D : ι → LadderTable)
    (u : ℕ → Bool) (N : ℕ)
    (bound : ∀ t, height (D t (otp Y ω₁)) (otp X ω₁) ≤ N)
    (rounds : ∀ t, let n := height (D t (otp Y ω₁)) (otp X ω₁)
      Scan.Rounds (imageHeights (D t) X Y a n) (imageHeights (D t) X Y b n)
        (imageHeights (D t) X Y c n) N u) :
    ∀ t, Pass (D t) a b hc X Y u := by
  intro t k hk
  exact (rounds t).realize (hk.trans_le (bound t))

end Moore.Reading
