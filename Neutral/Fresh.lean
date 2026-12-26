import Neutral.LongSize
/-! Pick a new triple above the entire preceding presentation.
M is the external predicate of measurability. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

structure Source (θ : K) (M : K → Prop) : Prop where
  inaccessible : θ.IsInaccessible
  large : ∀ ρ, M ρ → ρ.IsInaccessible
  many : ∀ ρ < θ, ∃ κ < θ, ρ < κ ∧ M κ

structure Triple (θ : K) (M : K → Prop) where
  a : K
  b : K
  c : K
  ma : M a
  mb : M b
  mc : M c
  ab : a < b
  bc : b < c
  small : c < θ

variable {M : K → Prop}
abbrev Line (θ : K) (M : K → Prop) := Stage θ → Triple θ M
def amount (u : Triple θ M) : K := 2 ^ u.c
def alphabet (u : Line θ M) : Book θ := fun i => Index (amount (u i))

namespace Source
variable (s : Source θ M)

theorem low (s : Source θ M) (u : Triple θ M) : amount u < θ :=
  s.inaccessible.isStrongPrelimit u.small

theorem bounded (s : Source θ M) (u : Line θ M) : Bounded (alphabet u) :=
  fun i => (mk_ord_toType _).trans_lt (s.low (u i))

def Cutoff (i : Stage θ) (f : ∀ j : Stage θ, j < i → Triple θ M) : K :=
  max #(Iio i) (⨆ j : Iio i, amount (f j.val j.property))

theorem fresh (s : Source θ M) (i : Stage θ) (f : ∀ j : Stage θ, j < i → Triple θ M) :
    ∃ u : Triple θ M, Cutoff i f < u.a := by
  have l : Cutoff i f < θ :=
    max_lt (past_small i) (iSup_lt_of_lt_cof_ord
      ((past_small i).trans_le s.inaccessible.le_cof_ord) fun j => s.low _)
  obtain ⟨a,b,m,g⟩ := s.many _ l
  obtain ⟨u,v,h,k⟩ := s.many _ b
  obtain ⟨w,x,y,z⟩ := s.many _ v
  exact ⟨⟨a,u,w,g,k,z,h,y,x⟩,m⟩

def line (s : Source θ M) : Line θ M :=
  (wellFounded_lt (α := Stage θ)).fix (C := fun _ => Triple θ M)
    (fun i f => (s.fresh i f).choose)

theorem separation (s : Source θ M) (i : Stage θ) :
    #(Iio i) < (s.line i).a ∧ #(Past (alphabet s.line) i) < (s.line i).a := by
  let f := fun (j : Stage θ) (_ : j < i) => s.line j
  have eq : s.line i = (s.fresh i f).choose := WellFounded.fix_eq _ _ _
  have l : Cutoff i f < (s.line i).a := by rw [eq]; exact (s.fresh i f).choose_spec
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  refine ⟨a,prefix_small (s.large _ (s.line i).ma) a ?_⟩
  intro j k
  let g (z : Iio i) := amount (f z.val z.property)
  have bd : BddAbove (range g) := ⟨θ,by rintro _ ⟨z,rfl⟩; exact (s.low _).le⟩
  exact (mk_ord_toType _).trans_lt ((le_ciSup bd (⟨j,k⟩ : Iio i)).trans_lt b)

theorem letter_room (s : Source θ M) (i : Stage θ) :
    #(Set (Past (alphabet s.line) i × Index ℵ₁ × Index (s.line i).c)) ≤
    #(alphabet s.line i) := by
  let u := s.line i
  have ac : u.a ≤ u.c := (u.ab.trans u.bc).le
  have small := (s.separation i).2.le.trans ac
  have large := (Iteration.Ground.Prepared.of_inaccessible (s.large _ u.mc)).large.le
  have inf := aleph0_lt_aleph_one.le.trans large
  rw [mk_set,alphabet,mk_ord_toType]
  apply power_le_power_left two_ne_zero
  exact Continuum.Iteration.ListName.prod inf small
    (Continuum.Iteration.ListName.prod inf ((mk_ord_toType _).le.trans large) (mk_ord_toType _).le)

end Source
end
end Neutral.Long
