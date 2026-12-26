import Neutral.LongRun
/-! Every bounded prefix is small. These estimates are for the
actual plan type, without passing to an unspecified dense subset. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Ordinal (ToType)

theorem past_card (i : Stage θ) : #(Iio i) = i.toOrd.val.card := by
  let f (x : Iio i) : i.toOrd.val.ToType :=
    ToType.mk ⟨x.val.toOrd.val,ToType.mk.symm.lt_iff_lt.mpr x.property⟩
  have inj : Function.Injective f := by
    intro x y h
    have e := ToType.mk.injective h
    have m : x.val.toOrd.val = y.val.toOrd.val := congrArg (fun z : Iio i.toOrd.val => z.val) e
    exact Subtype.ext (ToType.mk.symm.injective (Subtype.ext m))
  have surj : Function.Surjective f := by
    intro y
    let z : Stage θ := ToType.mk ⟨y.toOrd.val,lt_trans (show y.toOrd.val < i.toOrd.val from y.toOrd.property) (show i.toOrd.val < θ.ord from i.toOrd.property)⟩
    have eq : z.toOrd.val = y.toOrd.val := by simp [z,ToType.toOrd]
    have l : z < i := ToType.mk.symm.lt_iff_lt.mp (eq.trans_lt y.toOrd.property)
    refine ⟨⟨z,l⟩,ToType.mk.symm.injective (Subtype.ext ?_)⟩
    simp [f,ToType.toOrd,z]
  exact (mk_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (mk_toType _)

theorem past_small (i : Stage θ) : #(Iio i) < θ :=
  (past_card i).trans_lt (lt_ord.mp i.toOrd.property)

def Graph (p : Past L i) : Set (Σ j : Iio i, Letter L j.val) :=
  {x | p.val x.1.val = x.2}

theorem graph_inj (i : Stage θ) : Function.Injective (Graph (L := L) (i := i)) := by
  intro p q e
  apply Plan.ext
  funext j
  by_cases l : j < i
  · have m : ⟨⟨j,l⟩,q.val j⟩ ∈ Graph q := rfl
    rwa [← e] at m
  exact (p.off l).trans (q.off l).symm

theorem option_small {A : Type} (h : θ.IsInaccessible) (k : #A < θ) : #(Option A) < θ := by
  rw [mk_option]
  exact add_lt_of_lt h.aleph0_lt.le k (one_lt_aleph0.trans h.aleph0_lt)

theorem prefix_small {ρ : K} (h : ρ.IsInaccessible) {i : Stage θ} (l : #(Iio i) < ρ)
    (s : ∀ j < i, #(L j) < ρ) :
    #(Past L i) < ρ := by
  apply (mk_le_of_injective (graph_inj i)).trans_lt
  rw [mk_set,mk_sigma]
  exact h.isStrongPrelimit (sum_lt_of_isRegular h.isRegular l
    (fun j => option_small h (s j.val j.property)))

def Bounded (L : Book θ) := ∀ i, #(L i) < θ

theorem Bounded.past (s : Bounded L) (h : θ.IsInaccessible) (i : Stage θ) :
    #(Past L i) < θ := prefix_small h (past_small i) fun j _ => s j

theorem Bounded.next (s : Bounded L) (h : θ.IsInaccessible) (i : Stage θ) :
    #(Next L i) < θ := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt h.aleph0_lt.le (s.past h i) (option_small h (s i))

end
end Neutral.Long
