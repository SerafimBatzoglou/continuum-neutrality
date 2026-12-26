import Neutral.LongChain
import Moore.CommonCardinal
/-! A cofinal schedule on all codes of size at most θ. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

theorem powers (h : θ.IsInaccessible) (ρ) (l : ρ < θ) : θ ^ ρ ≤ θ :=
  (le_powerlt θ l).trans_eq (Common.inaccessible_power h)

theorem sets (h : θ.IsInaccessible) {P : Type} (s : #P ≤ θ) :
    #{x : Set P // #x < θ} ≤ θ :=
  Iteration.bounded_sets h.aleph0_lt.le le_rfl (powers h) s

def available (i : Stage θ) (s : Set (Whole L)) :=
  ∀ p ∈ s, used p.val ⊆ Iio i

theorem bounded (h : θ.IsInaccessible) {s : Set (Whole L)} (small : #s < θ) :
    ∃ i, available i s := by
  let S := ⋃ p : s, used p.val.val
  have m : #S < θ := Moore.ChainCondition.small_union h.isRegular small fun p =>
    (mk_le_aleph0_iff.mpr p.val.small.to_subtype).trans_lt h.aleph0_lt
  obtain ⟨i,t⟩ := Delta.bounded_stage h.isRegular (fun j : Stage θ => {j}) m
    (fun j _ => mem_iUnion.mpr ⟨j,rfl⟩)
  refine ⟨i,?_⟩
  intro p u x y
  obtain ⟨z,rfl⟩ := mem_iUnion.mp (t (mem_iUnion.mpr ⟨⟨p,u⟩,y⟩))
  exact z.property

theorem Bounded.whole (b : Bounded L) (h : θ.IsInaccessible) :
    #(Whole L) ≤ θ := by
  let f : (Σ i, Past L i) → Whole L := fun x => x.2.send
  have onto : Function.Surjective f := by
    intro p
    obtain ⟨i,v⟩ := bounded h ((mk_singleton p).trans_lt (one_lt_aleph0.trans h.aleph0_lt))
    exact ⟨⟨i,p.cut i⟩,p.sameCut (v p (mem_singleton _))⟩
  apply (mk_le_of_surjective onto).trans
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' (mk_ord_toType θ).le
    (ciSup_le' fun i => (b.past h i).le)).trans_eq (mul_eq_self h.aleph0_lt.le))

variable {X : Type}

def agenda (θ : K) (X : Type) (j : Stage θ) : Option X :=
  if e : Nonempty ((X × Stage θ) ↪ Stage θ) then
    (Function.partialInv (Classical.choice e : X × Stage θ ↪ Stage θ) j).map Prod.fst else none

theorem later (h : θ.IsInaccessible) (s : #X ≤ θ) (a : X) (i : Stage θ) :
    ∃ j ≥ i, agenda θ X j = some a := by
  have b : #(X × Stage θ) ≤ #(Stage θ) := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' s le_rfl).trans_eq (mul_eq_self h.aleph0_lt.le)
  have e := (le_def ..).mp b
  let f : X × Stage θ ↪ Stage θ := Classical.choice e
  suffices ∃ l, i ≤ f (a,l) by
    obtain ⟨l,k⟩ := this
    exact ⟨_,k,by rw [agenda,dite_eq_left e,Function.partialInv_left f.injective]; rfl⟩
  by_contra! t
  let g (l : Stage θ) : Iio i := ⟨_,t l⟩
  have inj : Function.Injective g := fun x y m => congrArg Prod.snd
    (f.injective (congrArg Subtype.val m))
  exact (past_small i).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
end
end Neutral.Long
