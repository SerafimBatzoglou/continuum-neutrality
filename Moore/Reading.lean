import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Uniqueness of a ladder-system reading

For countable ordinal indices we prove cofinal agreement of two continuous filtrations,
then find arbitrarily late common limits approached by common earlier nodes. The
oscillation output at any fixed address can be an arbitrary deterministic partial
bit stream. Bit `k` must be successfully tested as soon as ladder entry `k` is in
the earlier node. This gives precisely the finite-prefix constraint for a strictly
increasing ladder and initial-segment projections.
-/

namespace Moore.Reading

open Ordinal Cardinal

/-- The small type of ordinals strictly below the first uncountable ordinal. -/
abbrev I : Type := (ω₁).ToType

theorem bound {s : Set I} (hs : s.Countable) : ∃ x : I, ∀ y ∈ s, y < x := by
  apply not_isCofinal_iff.mp
  intro h
  have hx : Order.cof I ≤ ℵ₀ := (Order.cof_le h).trans (mk_le_aleph0_iff.mpr hs.to_subtype)
  rw [show Order.cof I = ℵ₁ by exact (cof_toType _).trans cof_omega_one] at hx
  exact aleph0_lt_aleph_one.not_ge hx

/-- A nonempty initial segment without a last member. -/
def Limit (δ : I) : Prop :=
  (∃ i, i < δ) ∧ ∀ i < δ, ∃ j, i < j ∧ j < δ

theorem limit_of_increasing (f : ℕ → I) (hf : ∀ n, f n < f (n+1)) :
    ∃ δ, Limit δ ∧ (∀ n, f n < δ) ∧ ∀ i < δ, ∃ n, i < f n := by
  obtain ⟨b, hb⟩ := bound (Set.countable_range f)
  have hu : {x : I | ∀ n, f n ≤ x}.Nonempty :=
    ⟨b, fun n => (hb _ ⟨n, rfl⟩).le⟩
  obtain ⟨δ, hδ, hmin⟩ := wellFounded_lt.has_min _ hu
  have hlt : ∀ n, f n < δ := fun n => (hf n).trans_le (hδ _)
  have hcof : ∀ i < δ, ∃ n, i < f n := by
    intro i hi
    by_contra h
    exact hmin i (fun n => le_of_not_gt fun hn => h ⟨n,hn⟩) hi
  refine ⟨δ, ⟨⟨f 0,hlt 0⟩, ?_⟩, hlt, hcof⟩
  intro i hi
  obtain ⟨n, hn⟩ := hcof i hi
  exact ⟨f n, hn, hlt n⟩

variable {Ω : Type}

/-- Increasing filtrations by countable sets, continuous at every nonzero limit. -/
structure Chain (Ω : Type) where
  node : I → Set Ω
  mono : Monotone node
  count : ∀ i, (node i).Countable
  cover : ∀ x, ∃ i, x ∈ node i
  cont : ∀ δ, Limit δ → ∀ x ∈ node δ, ∃ i < δ, x ∈ node i

namespace Chain

theorem capture (G : Chain Ω) (s : Set Ω) (hs : s.Countable) :
    ∃ i : I, s ⊆ G.node i := by
  choose t ht using G.cover
  obtain ⟨i, hi⟩ := bound (hs.image t)
  exact ⟨i, fun x hx => G.mono (hi (t x) ⟨x, hx, rfl⟩).le (ht x)⟩

theorem interlace (F G : Chain Ω) (i : I) :
    ∃ j, i < j ∧ F.node i ⊆ G.node j ∧ G.node i ⊆ F.node j := by
  obtain ⟨a, ha⟩ := G.capture (F.node i) (F.count i)
  obtain ⟨b, hb⟩ := F.capture (G.node i) (G.count i)
  obtain ⟨j,hj⟩ := bound (s := {i,a,b}) (by simp)
  exact ⟨j, hj i (by simp), ha.trans (G.mono (hj a (by simp)).le),
    hb.trans (F.mono (hj b (by simp)).le)⟩

theorem subset_at_limit (F G : Chain Ω) (δ : I) (hl : Limit δ)
    (h : ∀ i < δ, ∃ j < δ, F.node i ⊆ G.node j) : F.node δ ⊆ G.node δ := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := F.cont _ hl x hx
  obtain ⟨j, hj, hsub⟩ := h i hi
  exact G.mono hj.le (hsub hxi)

/-- The agreement set is cofinal, by taking limits of interlaced chains. -/
theorem common_above (F G : Chain Ω) (i : I) :
    ∃ j, i < j ∧ F.node j = G.node j := by
  choose step hs using F.interlace G
  let f : ℕ → I := fun n => step^[n] i
  have he : ∀ n, f (n+1) = step (f n) := fun n => Function.iterate_succ_apply' _ _ _
  obtain ⟨δ, hl, hlt, hcof⟩ := limit_of_increasing f (fun n => by
    rw [he]
    exact (hs _).1)
  refine ⟨δ, hlt 0, Set.Subset.antisymm (F.subset_at_limit G δ hl ?_)
    (G.subset_at_limit F δ hl ?_)⟩
  · intro x hx
    obtain ⟨n,hn⟩ := hcof x hx
    refine ⟨f (n+1), hlt _, (F.mono hn.le).trans ?_⟩
    rw [he]
    exact (hs _).2.1
  · intro x hx
    obtain ⟨n,hn⟩ := hcof x hx
    refine ⟨f (n+1), hlt _, (G.mono hn.le).trans ?_⟩
    rw [he]
    exact (hs _).2.2

/-- Common limit nodes above any given index which have cofinally many
common earlier nodes. This is the precise amount of club agreement needed. -/
theorem common_limit (F G : Chain Ω) (i : I) :
    ∃ δ, i < δ ∧ Limit δ ∧ F.node δ = G.node δ ∧
      ∀ k < δ, ∃ j < δ, k < j ∧ F.node j = G.node j := by
  choose step hs using F.common_above G
  let f : ℕ → I := fun n => step^[n] i
  have he : ∀ n, f (n+1) = step (f n) := fun n => Function.iterate_succ_apply' _ _ _
  have hinc : ∀ n, f n < f (n+1) := fun n => by rw [he]; exact (hs _).1
  obtain ⟨δ,hl,hlt,hcof⟩ := limit_of_increasing f hinc
  have hm : ∀ k < δ, ∃ j < δ, k < j ∧ F.node j = G.node j := by
    intro k hk
    obtain ⟨n,hn⟩ := hcof k hk
    refine ⟨f (n+1), hlt _, hn.trans (hinc _), ?_⟩
    rw [he]
    exact (hs _).2
  refine ⟨δ, hlt 0, hl, Set.Subset.antisymm (F.subset_at_limit G δ hl ?_)
    (G.subset_at_limit F δ hl ?_), hm⟩
  · intro k hk
    obtain ⟨j,hj,hkj,hfg⟩ := hm k hk
    exact ⟨j,hj, hfg ▸ F.mono hkj.le⟩
  · intro k hk
    obtain ⟨j,hj,hkj,hfg⟩ := hm k hk
    exact ⟨j,hj, hfg.symm ▸ G.mono hkj.le⟩

end Chain

/-- An address fixes all three functions. `cut` embeds the first uncountable
ordinal, and `ladder Y` lists the successive ladder entries on its projection.
The uniqueness proof only needs membership of these entries in the upper node. -/
structure Test (Ω : Type) where
  cut : I → Ω
  ladder : Set Ω → ℕ → Ω
  output : Set Ω → Set Ω → ℕ → Option Bool

/-- Even positions of the code give the order, odd positions give the key. -/
def Presents (D : Test Ω) (Y : Set Ω) (u : ℕ → Bool) (A : Set I) : Prop :=
  ∃ e : ℕ ≃ {i : I // D.cut i ∈ Y},
    (∀ m n, e m < e n ↔ u (2 * Nat.pair m n) = true) ∧
    (∀ n, (e n).val ∈ A ↔ u (2 * n + 1) = true)

private theorem le_of_self_strictMono {α : Type} [LinearOrder α] [WellFoundedLT α]
    {f : α → α} (hf : StrictMono f) (x : α) : x ≤ f x := by
  by_contra! h
  obtain ⟨y,hy,hmin⟩ := wellFounded_lt.has_min {z | f z < z} ⟨x,h⟩
  exact hmin (f y) (hf hy) hy

private theorem presentation_le {α : Type} [LinearOrder α] [WellFoundedLT α]
    {e f : ℕ ≃ α} {u : ℕ → Bool}
    (he : ∀ m n, e m < e n ↔ u (2 * Nat.pair m n) = true)
    (hf : ∀ m n, f m < f n ↔ u (2 * Nat.pair m n) = true) (n : ℕ) : e n ≤ f n := by
  have hmono : StrictMono (fun x => f (e.symm x)) := by
    intro x y hxy
    exact (hf _ _).mpr ((he _ _).mp (by simpa))
  simpa using le_of_self_strictMono hmono (e n)

theorem Presents.agree {D : Test Ω} {Y : Set Ω} {u : ℕ → Bool} {A B : Set I}
    (hA : Presents D Y u A) (hB : Presents D Y u B) {i : I} (hi : D.cut i ∈ Y) :
    i ∈ A ↔ i ∈ B := by
  obtain ⟨e,he,ha⟩ := hA
  obtain ⟨f,hf,hb⟩ := hB
  have hef : e = f := Equiv.ext fun n =>
    le_antisymm (presentation_le he hf n) (presentation_le hf he n)
  subst f
  let x : {j : I // D.cut j ∈ Y} := ⟨i,hi⟩
  simpa [x] using (ha (e.symm x)).trans (hb (e.symm x)).symm

/-- A reading requires the bit test at every eligible earlier node of a tail,
at each nonzero limit. Both presentations and the filtration are existential. -/
def Reads (D : Test Ω) (A : Set I) : Prop :=
  ∃ F : Chain Ω, ∀ δ, Limit δ →
    (∀ k, D.ladder (F.node δ) k ∈ F.node δ) ∧
    ∃ u : ℕ → Bool, Presents D (F.node δ) u A ∧
      ∃ t < δ, ∀ j < δ, t < j → ∀ k, D.ladder (F.node δ) k ∈ F.node j →
        D.output (F.node j) (F.node δ) k = some (u k)

/-- For a fixed address two readings may have different filtrations, but they
recover exactly the same key. No uniqueness assumption on either witness occurs. -/
theorem unique {D : Test Ω} {A B : Set I} (hA : Reads D A) (hB : Reads D B) : A = B := by
  obtain ⟨F,hF⟩ := hA
  obtain ⟨G,hG⟩ := hB
  ext i
  obtain ⟨a,ha⟩ := F.cover (D.cut i)
  obtain ⟨δ,haδ,hl,heq,hm⟩ := F.common_limit G a
  obtain ⟨hlad,u,hpresU,t,ht,hU⟩ := hF δ hl
  obtain ⟨_,v,hpresV,s,hs,hV⟩ := hG δ hl
  rw [← heq] at hV hpresV
  have huv : u = v := by
    funext k
    obtain ⟨b,hb,hbk⟩ := F.cont _ hl _ (hlad k)
    obtain ⟨j,hj,hmax,hfg⟩ :=
      hm (max t (max s b)) (max_lt ht (max_lt hs hb))
    obtain ⟨htj,hsbj⟩ := max_lt_iff.mp hmax
    obtain ⟨hsj,hbj⟩ := max_lt_iff.mp hsbj
    have hu := hU j hj htj k (F.mono hbj.le hbk)
    have hv := hV j hj hsj k
    rw [← hfg] at hv
    exact Option.some.inj (hu.symm.trans (hv (F.mono hbj.le hbk)))
  subst v
  exact hpresU.agree hpresV (F.mono haδ.le ha)

/-! ## Concrete four-cut decoder -/

noncomputable section
open Classical

namespace Scan

/-- A candidate point in the component of the complement of x with
left endpoint s. -/
def Hit (x w : Set ℕ) (s m : ℕ) : Prop :=
  s ≤ m ∧ m ∈ w ∧ ∀ j, s ≤ j → j ≤ m → j ∉ x

/-- The occupied components of the complement of x are indexed by their
left endpoints, starting at zero or immediately after an element of x. -/
def Occupied (x y z : Set ℕ) (s : ℕ) : Prop :=
  (s = 0 ∨ s - 1 ∈ x) ∧ (∃ m, Hit x y s m) ∧ (∃ m, Hit x z s m)

def prior (x y z : Set ℕ) (s : ℕ) : Finset ℕ :=
  (Finset.range s).filter (Occupied x y z)

theorem prior_card_lt {x y z : Set ℕ} {s t : ℕ} (hs : Occupied x y z s)
    (hst : s < t) : (prior x y z s).card < (prior x y z t).card := by
  apply Finset.card_lt_card
  have hsub : prior x y z s ⊆ prior x y z t := by
    intro j hj
    obtain ⟨hj', hp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj').trans hst), hp⟩
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hst,hs⟩, fun h =>
    (lt_irrefl s) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩

/-- The k-th oscillation bit is one iff the z-hit strictly precedes the y-hit.
The absence of a k-th occupied gap produces no output. -/
def read (x y z : Set ℕ) (k : ℕ) : Option Bool :=
  if h : ∃ s, Occupied x y z s ∧ (prior x y z s).card = k then
    let hs := (Nat.find_spec h).1
    some (decide (Nat.find hs.2.2 < Nat.find hs.2.1))
  else none

theorem read_at {x y z : Set ℕ} {s : ℕ} (hs : Occupied x y z s) :
    read x y z (prior x y z s).card =
      some (decide (Nat.find hs.2.2 < Nat.find hs.2.1)) := by
  have hh : ∃ t, Occupied x y z t ∧ (prior x y z t).card = (prior x y z s).card :=
    ⟨s, hs, rfl⟩
  have he : Nat.find hh = s := by
    refine (Nat.find_eq_iff hh).mpr ⟨⟨hs,rfl⟩, ?_⟩
    intro n hn h
    exact (prior_card_lt h.1 hn).ne h.2
  rw [read, dite_eq_left hh]
  generalize_proofs
  simp [he]

end Scan

abbrev LadderTable := Ordinal.{0} → ℕ → Ordinal.{0}

/-- Number of entries of a strictly increasing cofinal ladder strictly below
a bound, totalized by zero for invalid data. -/
def height (f : ℕ → Ordinal.{0}) (γ : Ordinal.{0}) : ℕ :=
  if h : ∃ n, γ ≤ f n then Nat.find h else 0

theorem lt_height_iff {f : ℕ → Ordinal.{0}} {γ : Ordinal.{0}} (hf : Monotone f)
    (h : ∃ n, γ ≤ f n) (k : ℕ) : k < height f γ ↔ f k < γ := by
  rw [height, dite_eq_left h]
  exact ⟨fun hlt => lt_of_not_ge (Nat.find_min h hlt),
    fun hlt => lt_of_not_ge fun hle => hlt.not_ge ((Nat.find_spec h).trans (hf hle))⟩

/-- Project a node below a fixed ordinal cut by retaining its elements
whose ordinal in c is smaller than the cut. -/
def proj {c : Ordinal.{0}} (X : Set c.ToType) (a : Ordinal.{0}) : Set c.ToType :=
  {x ∈ X | x.toOrd.val < a}

def otp {c : Ordinal.{0}} (Y : Set c.ToType) (a : Ordinal.{0}) : Ordinal.{0} :=
  typeLT ↥(proj Y a)

def imageHeights {c : Ordinal.{0}} (C : LadderTable) (X Y : Set c.ToType)
    (a : Ordinal.{0}) (n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∃ x ∈ proj X a,
    height (C (otp Y a)) (otp Y x.toOrd.val) = m}

def embedCut {c : Ordinal.{0}} (hc : ω₁ < c) (i : I) : c.ToType :=
  ToType.mk ⟨i.toOrd.val, lt_trans i.toOrd.property hc⟩

def liftEntry {c : Ordinal.{0}} (hc : ω₁ < c) (γ : Ordinal.{0}) : c.ToType :=
  if h : γ < c then ToType.mk ⟨γ,h⟩ else ToType.mk ⟨0, (omega_pos 1).trans hc⟩

/-- The concrete oscillation decoder. The intended inputs have
`ω₁ < a < b < c < ω₂`, a ladder table at countable limit ordinals,
and initial segments in the μ cut. Uniqueness needs only `ω₁ < c`. -/
def oscillation (C : LadderTable) (a b c : Ordinal.{0}) (hc : ω₁ < c) : Test c.ToType where
  cut := embedCut hc
  ladder Y k := liftEntry hc (C (otp Y ω₁) k)
  output X Y k :=
    let n := height (C (otp Y ω₁)) (otp X ω₁)
    Scan.read (imageHeights C X Y a n) (imageHeights C X Y b n)
      (imageHeights C X Y c n) k

theorem oscillation_unique {C : LadderTable} {a b c : Ordinal.{0}} {hc : ω₁ < c}
    {A B : Set I} (hA : Reads (oscillation C a b c hc) A)
    (hB : Reads (oscillation C a b c hc) B) : A = B := unique hA hB

/-- On intended nodes the μ-projection is an ordinal: exactly the ranks below
its order type occur in it. No condition is imposed on the other cuts here. -/
def InitialMu {c : Ordinal.{0}} (X : Set c.ToType) : Prop :=
  otp X ω₁ < ω₁ ∧ ∀ x : c.ToType, x.toOrd.val < ω₁ →
    (x ∈ X ↔ x.toOrd.val < otp X ω₁)

def LadderAt (C : LadderTable) (δ : Ordinal.{0}) : Prop :=
  StrictMono (C δ) ∧ (∀ k, C δ k < δ) ∧ ∀ γ < δ, ∃ n, γ ≤ C δ n

theorem ladder_mem {C : LadderTable} {a b c : Ordinal.{0}} {hc : ω₁ < c}
    {X Y : Set c.ToType} (hx : InitialMu X) (hy : InitialMu Y)
    (hl : LadderAt C (otp Y ω₁)) (k : ℕ) :
    (oscillation C a b c hc).ladder Y k ∈ X ↔ C (otp Y ω₁) k < otp X ω₁ := by
  have hlt := (hl.2.1 k).trans hy.1
  change liftEntry hc (C (otp Y ω₁) k) ∈ X ↔ _
  rw [liftEntry, dite_eq_left (hlt.trans hc)]
  have hv : (ToType.mk (o := c) ⟨C (otp Y ω₁) k,hlt.trans hc⟩).toOrd.val =
      C (otp Y ω₁) k := by simp [ToType.toOrd]
  rw [hx.2 _ (hv.trans_lt hlt), hv]

/-- A limit reading tests precisely the first n bits, where n is the number
of ladder entries below the earlier μ-cut. -/
theorem prefix_iff {C : LadderTable} {a b c : Ordinal.{0}} {hc : ω₁ < c}
    {X Y : Set c.ToType} (hx : InitialMu X) (hy : InitialMu Y)
    (hxy : otp X ω₁ < otp Y ω₁) (hl : LadderAt C (otp Y ω₁)) (u : ℕ → Bool) :
    (∀ k, (oscillation C a b c hc).ladder Y k ∈ X →
      (oscillation C a b c hc).output X Y k = some (u k)) ↔
    (∀ k < height (C (otp Y ω₁)) (otp X ω₁),
      (oscillation C a b c hc).output X Y k = some (u k)) := by
  apply forall_congr'
  intro k
  rw [ladder_mem hx hy hl k, lt_height_iff hl.1.monotone (hl.2.2 _ hxy)]

/-- Usual formulation of the reading check using a finite length n. Any
further syntactic checks on the other cuts and the triple may be conjoined. -/
def PrefixReads (C : LadderTable) (a b c : Ordinal.{0}) (hc : ω₁ < c) (A : Set I) : Prop :=
  ∃ F : Chain c.ToType, (∀ i, InitialMu (F.node i)) ∧
    StrictMono (fun i => otp (F.node i) ω₁) ∧
    ∀ δ, Limit δ → LadderAt C (otp (F.node δ) ω₁) ∧
      ∃ u : ℕ → Bool, Presents (oscillation C a b c hc) (F.node δ) u A ∧
        ∃ t < δ, ∀ j < δ, t < j →
          ∀ k < height (C (otp (F.node δ) ω₁)) (otp (F.node j) ω₁),
            (oscillation C a b c hc).output (F.node j) (F.node δ) k = some (u k)

theorem PrefixReads.reads {C : LadderTable} {a b c : Ordinal.{0}} {hc : ω₁ < c}
    {A : Set I} (h : PrefixReads C a b c hc A) : Reads (oscillation C a b c hc) A := by
  obtain ⟨F,hF,hinc,hread⟩ := h
  refine ⟨F, ?_⟩
  intro δ hlim
  obtain ⟨hl,u,hpres,t,ht,hpass⟩ := hread δ hlim
  refine ⟨fun k => (ladder_mem (hF δ) (hF δ) hl k).mpr (hl.2.1 k), u, hpres, t, ht, ?_⟩
  intro j hj htj
  exact (prefix_iff (hF j) (hF δ) (hinc hj) hl u).mpr (hpass j hj htj)

theorem prefix_unique {C : LadderTable} {a b c : Ordinal.{0}} {hc : ω₁ < c}
    {A B : Set I} (hA : PrefixReads C a b c hc A) (hB : PrefixReads C a b c hc B) :
    A = B := unique hA.reads hB.reads

end
end Moore.Reading
