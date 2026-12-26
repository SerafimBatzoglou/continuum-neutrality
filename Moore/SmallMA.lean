import Moore.SmallPFA

/-!
# Two consequences of PFA

For ccc orders put all the elements of a chosen maximal antichain
into the closure of its dense set. To contradict CH use the finite
binary sequences, asking for a disagreement with each real.
-/
namespace Moore.PhiTree
open Set Cardinal
open Continuum (CCC Compatible)
open scoped Classical
noncomputable section

theorem ccc_proper {P : Type} [Preorder P] (cc : CCC P) : Proper P := by
  choose A sub anti max' using (Continuum.antichain (P := P))
  let X := P ⊕ Set P
  let g : X → Set X := Sum.elim (fun _ => ∅) (fun D => Sum.inl '' A D)
  have small (x) : (g x).Countable := by
    cases x with
    | inl p => exact countable_empty
    | inr D => exact (cc _ (anti D)).image _
  let f := fun a : Finset X => ⋃ x ∈ (↑a : Set X), g x
  refine ⟨X,Sum.inl,Sum.inr,f,Sum.inl_injective,fun a => a.finite_toSet.countable.biUnion
    (fun x _ => small x),?_⟩
  intro M _ closed p _
  refine ⟨p,le_rfl,?_⟩
  intro D mem dense r _
  obtain ⟨y,yr,my⟩ := dense r
  obtain ⟨d,md,z,zy,zd⟩ := max' D y my
  refine ⟨d,sub D md,?_,z,zy.trans yr,zd⟩
  exact closed {Sum.inr D} (by simpa using mem)
    (mem_iUnion₂.mpr ⟨Sum.inr D,Finset.mem_singleton_self _,mem_image_of_mem _ md⟩)

theorem PFA.martin (pfa : PFA) : Martin :=
  fun P _ cc => pfa P (ccc_proper cc)

namespace Martin

structure Digit where
  val : Bool

instance : Preorder Digit where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ e f := e.trans f

theorem digit_ccc : CCC Digit := by
  have inj : Function.Injective Digit.val := by rintro ⟨x⟩ ⟨y⟩ e; exact congrArg Digit.mk e
  let _ := inj.countable
  exact fun s _ => Set.to_countable s

theorem not_CH (ma : Martin) : (ℵ₁ : Cardinal.{0}) < 2 ^ ℵ₀ := by
  by_contra! small
  have bound : #(ℕ → Bool) ≤ ℵ₁ := by
    rw [mk_arrow,mk_bool,mk_nat,lift_id,lift_id]
    exact small
  let b : Seq Digit := ⟨0,fun _ => ⟨false⟩⟩
  let D (u : ℕ → Bool) := {x : Seq Digit | ∃ k < x.len, (x.data k).val ≠ u k}
  have dense (u) (p) (_ : p ≤ b) : ∃ q ≤ p, q ∈ D u := by
    let a : Digit := ⟨!(u p.len)⟩
    let f (k : ℕ) := if k = p.len then a else p.data k
    refine ⟨⟨p.len+1,f⟩,⟨Nat.le_succ _,?_⟩,p.len,Nat.lt_succ_self _,?_⟩
    · exact fun k h => by simp [f,h.ne]
    simp [f,a]
  obtain ⟨G,_,dir,_,hit⟩ := ma _ (ma.sequence_ccc digit_ccc) b _ bound D dense
  let r := fun k => decide (∃ x ∈ G, k < x.len ∧ (x.data k).val = true)
  obtain ⟨x,m,k,h,ne⟩ := hit r
  apply ne
  apply Bool.eq_iff_iff.mpr
  rw [show r k = _ from rfl,decide_eq_true_iff]
  constructor
  · exact fun e => ⟨x,m,h,e⟩
  rintro ⟨y,n,l,e⟩
  obtain ⟨z,_,zx,zy⟩ := dir _ m _ n
  have eq : x.data k = y.data k := (show z.data k = x.data k from zx.2 k h).symm.trans (zy.2 k l)
  exact (congrArg Digit.val eq).trans e

end Martin

theorem PFA.not_CH (pfa : PFA) : (ℵ₁ : Cardinal.{0}) < 2 ^ ℵ₀ := pfa.martin.not_CH

end
end Moore.PhiTree

