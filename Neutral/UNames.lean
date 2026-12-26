import Neutral.UGate
import Neutral.FullLift
/-! Turn the guarded ladder relation into a total name and record the
precise success condition required of the generic writer. -/
namespace Neutral.UBool
open Moore Moore.PsiBool Moore.Reading ListStep ListStep.Prefix DBool Ordinal Set
open Continuum (Value)
open Continuum.Value (some_at imp_at)
noncomputable section
variable {P : Type} [Preorder P] {p q : P} {N : Input P} {X : Data P}
  {T : Iteration.Table P} {δ : I}

def ix (i : I) := index (lv_lt i)

theorem lt (i j : I) : ix i < ix j ↔ i < j := by
  rw [← PsiBool.points,ix,ix,point_index,point_index,lv_ord]

theorem onto (u : Iteration.Mu) : ∃ i, ix i = u :=
  ⟨lev (point u),(point_eq ..).mp (by rw [ix,point_index,lv_lev (point_lt u)])⟩

def inputsOf (h : Iteration.Ladder T) (X : Data P) : Input P where
  C a := T (ix a.1,a.2.1,ix a.2.2)
  X d n := cell X 6 (lv d) n
  good := by
    intro d m p
    have l : Order.IsSuccLimit (point (ix d)) := by rw [ix,point_index]; exact m
    obtain ⟨v,e,a,b,c⟩ := h _ l p
    refine ⟨?_,?_,fun n i w => (lt ..).mp (a n _ w),
      fun n k z i j u w => (lt ..).mp (b n k z _ _ u w),?_⟩
    · refine fun n => (some_at ..).mpr ?_
      intro q k
      obtain ⟨r,t,i,w⟩ := (some_at ..).mp (v n) q k
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨r,t,j,w⟩
    · intro n i j u w
      have z := (point_eq ..).mpr (e n (ix i) (ix j) u w)
      simpa only [ix,point_index,lv_inj.eq_iff] using z
    intro x y
    apply (some_at ..).mpr
    intro q k
    obtain ⟨r,t,n,w⟩ := (some_at ..).mp (c (ix x) ((lt ..).mpr y)) q k
    refine ⟨r,t,n,(some_at ..).mpr ?_⟩
    intro s u
    obtain ⟨z,j,i,f⟩ := (some_at ..).mp w s u
    obtain ⟨v,hv⟩ := onto i.val
    have low : x ≤ v := le_of_not_gt fun g => i.property.not_gt (hv ▸ (lt ..).mpr g)
    refine ⟨z,j,⟨v,low⟩,?_⟩
    change (T (ix d,n,ix v)).atCond z
    rwa [hv]

theorem schedule (e : (admissible (X 5)).atCond p) :
    ∃ T : Iteration.Table P, Iteration.Ladder T ∧ CutsAt p X T := by
  let t := fun d n i => X 5 [d,n,i]
  have ok : (admissible (tab t)).atCond p := e
  obtain ⟨T,h,k⟩ := schedule_ladder t
  exact ⟨T,h,comparisons_stable ok (k _ ok)⟩

abbrev WriterName (P : Type) [Preorder P] := I → Choice P Piece

def Done (N : Input P) (f : WriterName P) (δ : I) (p : P) (z : Moore.Word) :=
  ∃ (y : Row δ) (w : Writer), N.fixes p y ∧ (∀ n, (f (y.1.seq n)).pick p (w (y.1.seq n))) ∧
    Writes (w ∘ y.1.seq) z ∧ ∃ j, y.2 = column z j

def Serves (N : Input P) := ∃ f : WriterName P, ∀ δ, AtLimit δ →
  ∀ p, ∃ q ≤ p, ∃ z, Done N f δ q z

theorem choices (h : Serves N) :
    ∃ (f : WriterName P) (Z : I → Choice P Moore.Word),
      ∀ δ, AtLimit δ → ∀ p z, (Z δ).pick p z → Done N f δ p z := by
  obtain ⟨f,k⟩ := h
  have b (δ) : ∃ Z : Choice P Moore.Word, AtLimit δ → ∀ p z, Z.pick p z → Done N f δ p z := by
    by_cases m : AtLimit δ
    · obtain ⟨Z,e⟩ := Choice.choose _ (k δ m) (by
        rintro p q z l ⟨y,w,a,d,u⟩
        exact ⟨y,w,N.down l a,fun n => (f _).down l (d n),u⟩)
      exact ⟨Z,fun _ => e⟩
    exact ⟨⟨fun _ z => z = fun _ => false,fun _ a => a,fun a b => a.trans b.symm,
      fun p => ⟨p,le_rfl,_,rfl⟩⟩,fun l => (m l).elim⟩
  choose Z e using b
  exact ⟨f,Z,e⟩
end
end Neutral.UBool
