import Moore.Future

/-!
# Binary prefixes and tags for the independent family

An ordinal β of the input word is sent to ω + β. The first ω bits
hold the tag. The inequality β ≤ ω + β is essential since an output
prefix may only use the corresponding input prefix.
-/

namespace Moore.PathFamily
open Branches Ordinal Cardinal Set
open scoped Classical
noncomputable section

def Diamond : Prop :=
  ∃ D : Level → Set Level, ∀ X : Set Level, IsStationary {i | D i = X ∩ Iio i}

abbrev Path := Level → Bool
abbrev Seg (X : Type) := Σ i : Level, Iio i → X
abbrev Mark := ℕ × Bool

def nat (n : ℕ) : Level := ToType.mk ⟨n,(natCast_lt_omega0 n).trans omega0_lt_omega_one⟩

theorem nat_inj : Function.Injective nat := by
  intro n m e
  exact Nat.cast_injective (R := Ordinal.{0})
    (congrArg Subtype.val (ToType.mk.injective e))

theorem Diamond.ch (h : Diamond) : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ := by
  obtain ⟨D,guess⟩ := h
  let base : Level := ToType.mk ⟨ω,omega0_lt_omega_one⟩
  have low (n) : nat n < base := ToType.mk.strictMono (natCast_lt_omega0 n)
  have all (X : Set ℕ) : ∃ i, nat ⁻¹' (D i) = X := by
    obtain ⟨i,m,le⟩ := (guess (nat '' X)).isCofinal base
    refine ⟨i,?_⟩
    rw [show D i = _ from m,preimage_inter,preimage_image_eq _ nat_inj]
    exact inter_eq_self_of_subset_left (fun n _ => (low n).trans_le le)
  have le := mk_le_of_surjective (show Function.Surjective (fun i => nat ⁻¹' D i) from all)
  rw [mk_set,mk_nat,level_card] at le
  exact le.antisymm (aleph_one_le_iff.mpr (cantor _))

variable {X : Type}

def Initial (x y : Seg X) : Prop :=
  x.1 ≤ y.1 ∧ ∀ j (h : j < x.1) (k : j < y.1), x.2 ⟨j,h⟩ = y.2 ⟨j,k⟩

namespace Initial
variable {x y z : Seg X}

theorem refl (x : Seg X) : Initial x x := ⟨le_rfl,fun _ _ _ => rfl⟩

theorem trans (xy : Initial x y) (yz : Initial y z) : Initial x z :=
  ⟨xy.1.trans yz.1,fun j h k => (xy.2 j h (h.trans_le xy.1)).trans
    (yz.2 j (h.trans_le xy.1) k)⟩

theorem unique (xz : Initial x z) (yz : Initial y z) (e : x.1 = y.1) : x = y := by
  rcases x with ⟨i,f⟩
  rcases y with ⟨j,g⟩
  change i = j at e
  subst j
  have eq : f = g := by
    funext a
    have h : a.val < z.1 := (show a.val < i from a.property).trans_le xz.1
    exact (xz.2 _ a.property h).trans (yz.2 _ a.property h).symm
  exact congrArg (Sigma.mk i) eq

end Initial

def part (x : Seg X) (i : Level) (le : i ≤ x.1) : Seg X :=
  ⟨i,fun j => x.2 ⟨j.val,(show j.val < i from j.property).trans_le le⟩⟩

theorem part_initial (x : Seg X) (i : Level) (le : i ≤ x.1) :
    Initial (part x i le) x := ⟨le,fun _ _ _ => rfl⟩

def seg (p : Path) (i : Level) : Seg Bool := ⟨i,fun j => p j⟩

theorem seg_eq {p q : Path} {i : Level} :
    seg p i = seg q i ↔ ∀ j < i, p j = q j := by
  constructor
  · intro eq
    have e : (fun j : Iio i => p j) = fun j : Iio i => q j :=
      eq_of_heq (Sigma.mk.inj eq).2
    exact fun j hj => congrFun e ⟨j,hj⟩
  intro h
  exact congrArg (Sigma.mk i) (funext fun j => h j.val j.property)

def pad (s : Seg Bool) : Path := fun j => if h : j < s.1 then s.2 ⟨j,h⟩ else false

theorem padded (p : Path) (i : Level) : seg (pad (seg p i)) i = seg p i :=
  seg_eq.mpr fun j h => by simp [pad,seg,h]

theorem countable_sum (i : Level) : ω + i.toOrd.val < (ω₁ : Ordinal.{0}) := by
  have le : i.toOrd.val.card ≤ ℵ₀ :=
    lt_aleph_one_iff.mp (lt_ord.mp (i.toOrd.property.trans_eq (ord_aleph 1).symm))
  refine lt_of_lt_of_eq ?_ (ord_aleph 1)
  rw [lt_ord,card_add,card_omega0,lt_aleph_one_iff]
  exact add_le_aleph0.mpr ⟨le_rfl,le⟩

def shift (i : Level) : Level := ToType.mk ⟨ω + i.toOrd.val,countable_sum i⟩

theorem shift_inj : Function.Injective shift := by
  intro i j h
  have same : ω + i.toOrd.val = ω + j.toOrd.val := congrArg Subtype.val (ToType.mk.injective h)
  exact ToType.mk.symm.injective (Subtype.ext (add_left_cancel same))

theorem le_shift (i : Level) : i ≤ shift i := by
  apply ToType.mk.symm.le_iff_le.mp
  rw [shift,OrderIso.symm_apply_apply]
  exact le_add_of_nonneg_left (a := i.toOrd.val) (b := ω) zero_le

theorem apart (n : ℕ) (i : Level) : nat n < shift i :=
  ToType.mk.strictMono ((natCast_lt_omega0 n).trans_le (le_add_of_nonneg_right zero_le))

def number : Mark ↪ ℕ :=
  ⟨_,Classical.choose_spec (Countable.exists_injective_nat Mark)⟩

def tagged (p : Path) (m : Mark) : Path := fun i =>
  decide (nat (number m) = i ∨ ∃ j, shift j = i ∧ p j = true)

theorem tagged_mark (p : Path) (m t : Mark) :
    tagged p m (nat (number t)) = true ↔ m = t := by
  rw [tagged,decide_eq_true_iff]
  constructor
  · rintro (h|⟨j,h,_⟩)
    · exact number.injective (nat_inj h)
    exact ((apart _ j).ne h.symm).elim
  exact fun h => Or.inl (by rw [h])

theorem tagged_bit (p : Path) (m : Mark) (i : Level) : tagged p m (shift i) = p i := by
  apply Bool.eq_iff_iff.mpr
  rw [tagged,decide_eq_true_iff]
  constructor
  · rintro (h|⟨j,e,h⟩)
    · exact ((apart _ i).ne h).elim
    exact shift_inj e ▸ h
  exact fun h => Or.inr ⟨i,rfl,h⟩

theorem tagged_inj : Function.Injective (Function.uncurry tagged) := by
  rintro ⟨p,m⟩ ⟨q,t⟩ eq
  change tagged p m = tagged q t at eq
  have mark := (tagged_mark p m t).mp (by rw [eq,tagged_mark])
  have word : p = q := funext fun i =>
    (tagged_bit p m i).symm.trans ((congrFun eq (shift i)).trans (tagged_bit q t i))
  exact Prod.ext word mark

theorem tagged_local (m : Mark) {p q : Path} {i : Level} (e : seg p i = seg q i) :
    seg (tagged p m) i = seg (tagged q m) i := by
  apply seg_eq.mpr
  intro j hj
  simp only [tagged]
  have eq : (∃ k, shift k = j ∧ p k = true) ↔ (∃ k, shift k = j ∧ q k = true) := by
    constructor
    · rintro ⟨k,rfl,h⟩
      exact ⟨k,rfl,(seg_eq.mp e k ((le_shift k).trans_lt hj)).symm.trans h⟩
    rintro ⟨k,rfl,h⟩
    exact ⟨k,rfl,(seg_eq.mp e k ((le_shift k).trans_lt hj)).trans h⟩
  simp only [eq]

end
end Moore.PathFamily

