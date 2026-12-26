import PaperII.CHFirstScale

/-! # The three ordered blocks of critical points -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}
variable {a b : O}


abbrev Ix := Fin 3 ×ₗ ℕ

instance : Countable Ix := ofLex.injective.countable

def lane (x : Ix) := (ofLex x).1

def atLane (i : Fin 3) (n : ℕ) : Ix := toLex (i,n)

theorem lane_le {x y : Ix} (h : x ≤ y) : lane x ≤ lane y :=
  (Prod.Lex.le_iff.mp h).elim (fun a => a.le) (fun b => b.1.le)

theorem lane_lt {x y : Ix} (h : lane x < lane y) : x < y :=
  Prod.Lex.lt_iff.mpr (.inl h)

def Prior (E : Set c.ToType) (x : Ix) (f : ∀ y, y < x → c.ToType) :=
  E ∪ Set.range (fun j : Iio x => f j.val j.property)

theorem prior_count {E : Set c.ToType} (e : E.Countable)
    (x : Ix) (f : ∀ y, y < x → c.ToType) : (Prior E x f).Countable :=
  e.union (countable_range _)

variable {F : Set (PT P c)} {G : Set (ST P c)} {E : Set c.ToType} {S : Scale P a b c}

structure Markers (S : Scale P a b c) (F : Set (PT P c)) (G : Set (ST P c)) (E : Set c.ToType) where
  pt : Ix → c.ToType
  fresh : ∀ x, S.Fresh F G (E ∪ pt '' Iio x) (lane x) (pt x)
  high : ∀ x i, i < lane x → coord a b c i < (pt x).toOrd.val

theorem markers (S : Scale P a b c) [Nonempty P]
    (f : F.Countable) (g : G.Countable) (e : E.Countable) : Nonempty (Markers S F G E) := by
  let constant (i : Fin 3) : PT P c := fun _ _ =>
    if h : coord a b c i < c then ToType.mk ⟨_,h⟩ else ToType.mk ⟨0,(omega_pos 1).trans S.cuts.mu⟩
  let F' := F ∪ range constant
  have f' : F'.Countable := f.union (countable_range _)
  let y : Ix → c.ToType := (wellFounded_lt (α := Ix)).fix (C := fun _ => c.ToType)
    fun x r => (S.fresh f' g (prior_count e x r) (lane x)).choose
  have fresh (x) : S.Fresh F' G (E ∪ y '' Iio x) (lane x) (y x) := by
    let r := fun j (_ : j < x) => y j
    have u : y x = (S.fresh f' g (prior_count e x r) (lane x)).choose :=
      WellFounded.fix_eq _ _ _
    have v : Prior E x r = E ∪ y '' Iio x := by
      unfold Prior
      congr 1
      exact Subset.antisymm (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩)
        (by rintro _ ⟨j,b,rfl⟩; exact ⟨⟨j,b⟩,rfl⟩)
    rw [u,← v]
    exact (S.fresh f' g (prior_count e x r) (lane x)).choose_spec
  refine ⟨y,fun x => (fresh x).mono subset_union_left Subset.rfl Subset.rfl,?_⟩
  intro x i t
  have u : coord a b c i < coord a b c (lane x) := by
    rw [← S.eq,← S.eq]
    exact ord_lt_ord.mpr (S.inc t)
  have v : coord a b c i < c := u.trans_le ((S.eq _).symm.le.trans (S.le _))
  let p := Classical.arbitrary P
  have m : (constant i [] p).toOrd.val = coord a b c i := by
    simp [constant,v,ToType.toOrd]
  have d := (fresh x).dominates (constant i) (Or.inr (mem_range_self _))
    [] (by simp [Uses]) p (m.trans_lt u)
  exact m.symm.trans_lt (show (constant i [] p).toOrd.val < (y x).toOrd.val from
    ToType.mk.symm.strictMono d)

namespace Markers
variable (W : Markers S F G E) {z : Finset Ix} {x : Ix}

def args (z : Finset Ix) := E ∪ W.pt '' (↑z : Set Ix)

theorem arg_mono : Monotone W.args :=
  fun _ _ h => union_subset_union_right _ (image_mono h)

theorem arg_insert (z : Finset Ix) (x : Ix) :
    W.args (insert x z) = insert (W.pt x) (W.args z) := by
  ext y
  simp [args,or_left_comm]

theorem arg_nil : W.args ∅ = E := by simp [args]

theorem arg_fin (e : E.Finite) (z : Finset Ix) : (W.args z).Finite :=
  e.union (z.finite_toSet.image _)

theorem last (l : ∀ y ∈ z, y < x) : S.Fresh F G (W.args z) (lane x) (W.pt x) :=
  (W.fresh x).mono Subset.rfl Subset.rfl
    (union_subset_union_right _ (image_mono (show ↑z ⊆ Iio x from fun _ h => l _ h)))

theorem sub {F' G'} (u : F' ⊆ F) (v : G' ⊆ G) {R : Set c.ToType} (t : R ⊆ E) :
    ∃ V : Markers S F' G' R, V.pt = W.pt :=
  ⟨⟨W.pt,fun x => (W.fresh x).mono u v (union_subset_union_left _ t),W.high⟩,rfl⟩

theorem fixed (cl : S.Closed F G) (b : FixedOn G E) (z : Finset Ix) :
    FixedOn G (W.args z) := by
  induction z using Finset.induction_on_max with
  | empty => rwa [arg_nil]
  | insert x z h k =>
    rw [W.arg_insert]
    exact (W.last h).fix cl k

def pin (z : Finset Ix) (i : Fin 3) := W.pt '' {x ∈ (↑z : Set Ix) | lane x = i}

def slice (z : Finset Ix) (i : Fin 3) := z.filter (fun x => lane x ≤ i)

theorem sliced {i : Fin 3} {x : Ix} (h : x ∈ slice z i) : lane x ≤ i :=
  (Finset.mem_filter.mp h).2

theorem pin_arg {i : Fin 3} {y} (h : y ∈ W.pin z i) : y ∈ W.args (slice z i) := by
  obtain ⟨x,⟨l,v⟩,rfl⟩ := h
  exact .inr ⟨x,Finset.mem_filter.mpr ⟨l,v.le⟩,rfl⟩

theorem pin_high {i : Fin 3} {y} (h : y ∈ W.pin z i) : S.high i y := by
  obtain ⟨x,⟨_,rfl⟩,rfl⟩ := h
  exact (W.fresh x).high

theorem pin_inside {i : Fin 3} {y} (h : y ∈ W.pin z i) :
    y.toOrd.val < coord a b c i := by
  obtain ⟨x,⟨_,rfl⟩,rfl⟩ := h
  exact (W.fresh x).cut

theorem upper (z : Finset Ix) (i : Fin 3) :
    ∃ r, ∀ y ∈ slice z i, y < atLane i r := by
  let n := z.sup fun x => (ofLex x).2
  refine ⟨n+1,?_⟩
  intro y m
  obtain ⟨l,b⟩ := Finset.mem_filter.mp m
  rcases lt_or_eq_of_le b with d|d
  · exact lane_lt d
  exact Prod.Lex.lt_iff.mpr (.inr ⟨d,Nat.lt_succ_of_le
    (Finset.le_sup (f := fun x => (ofLex x).2) l)⟩)

variable [Preorder P]

def lower (z : Finset Ix) (p : P) := Eval F (W.args z) p

theorem below_slice (cl : S.Closed F G) (z : Finset Ix) (p : P)
    {i : Fin 3} {x : c.ToType} (u : x.toOrd.val < coord a b c i) (k : x ∈ W.lower z p) :
    x ∈ W.lower (slice z i) p := by
  induction z using Finset.induction_on_max with
  | empty => exact k
  | insert j z h ih =>
    rcases le_or_gt (lane j) i with l|l
    · have a : slice (insert j z) i = insert j z := by
        apply Finset.filter_true_of_mem
        intro y v
        rcases Finset.mem_insert.mp v with rfl|v
        · exact l
        exact (lane_le (h _ v).le).trans l
      exact a.symm ▸ k
    have v : x < W.pt j := ToType.mk.symm.lt_iff_lt.mp (u.trans (W.high _ _ l))
    have t : slice (insert j z) i = slice z i := by
      rw [slice,Finset.filter_insert,ite_eq_right l.not_ge]
      rfl
    rw [t]
    apply ih
    unfold lower at k
    rw [arg_insert] at k
    exact (W.last h).endExtension cl _ _ k v

theorem lower_mono (p : P) : Monotone (fun z => W.lower z p) :=
  fun _ _ h => Eval.mono Subset.rfl (W.arg_mono h)

theorem into (p : P) (i : Fin 3) : W.lower (slice z i) p ⊆ W.lower z p :=
  W.lower_mono p (Finset.filter_subset _ _)

end Markers

end
end PaperII.CHFirst
