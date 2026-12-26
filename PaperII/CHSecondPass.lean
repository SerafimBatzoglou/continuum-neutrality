import PaperII.CHSecondGuard
import Neutral.Widths

/-! # From guarded input to literal bounded replies along the projection -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (env)
open scoped Flypitch bSet
variable {Q : Type} [Preorder Q] {θ : Cardinal.{0}} {A : Address} {r : Q}

variable [Nonempty P] [Nonempty Q] {u : Tuple θ P} {t : P}
    (big : ℵ₁ < θ) (top : ∀ p, p ≤ t) (π : CH.Cut P Q)

include big in
omit [Preorder P] [Nonempty P] in
theorem narrow_ord (p : P) (c : O) (m : c ≤ ω₁) : Narrow (ordName big p c m) := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    rw [ordName,Narrow]
    exact ⟨(mk_toType c).trans_lt (((Ordinal.card_le_card m).trans_eq (card_omega 1)).trans_lt big),
      fun i => ih _ i.toOrd.property _⟩

include top in
theorem layout_eq (v : BCode.E → SmallName θ P) :
    SmallName.interpretation ∘ layout big BCode.b t u v =
      env (SmallName.interpretation ∘ u) (SmallName.interpretation ∘ v) := by
  funext i
  rcases i with _|(_|_)
  · exact ord_eq big top _ _
  · rfl
  · rfl

omit [Nonempty P] [Nonempty Q] in
theorem layout_map (v : BCode.E → SmallName θ P) :
    layout big BCode.b (π.send t) (SmallName.map π.send ∘ u) (SmallName.map π.send ∘ v)
      = SmallName.map π.send ∘ layout big BCode.b t u v := by
  funext i
  rcases i with _|(_|_)
  · exact (ord_map ..).symm
  · rfl
  · rfl

include top in
theorem default_reply (p : P) (h : ¬ ∃ q ≤ p, (omega u).atCond q ∧ (guard u).atCond q) :
    SmallName.check BCode.b.sentence.matrix
      (layout big BCode.b t u (fun _ => ordName big t ω₁ le_rfl)) p := by
  rw [← check_value]
  erw [layout_eq (u := u) big top]
  let w : BCode.E → SmallName θ P := fun _ => ordName big t ω₁ le_rfl
  have eq : SmallName.interpretation ∘ w = fun _ => ground P ω₁ := funext fun _ => ord_eq big top _ _
  change (truth ((Matrix.omega (BCode.slot 1)).imp
    ((BCode.guardB.imp BCode.reply).compile BCode.slot)) (env _ (SmallName.interpretation ∘ w))).atCond p
  rw [eq]
  change (truth ((Matrix.omega (BCode.slot 1)).imp
    ((BCode.guardB.imp BCode.reply).compile BCode.slot)) (raw u)).atCond p
  have inf := (aleph0_lt_aleph_one.trans big).le
  have pack : Packed θ (raw u (BCode.slot 1)) := subtree inf (u none)
  rw [truth_imp,imp_at,Preparation.Batch.wider_omega _ _ inf pack,Bounded.Test.compile,
    truth_imp]
  intro q l o
  exact (imp_at ..).mpr fun r k g => (h ⟨r,k.trans l,Value.down _ k o,g⟩).elim

include top in
theorem raised (h : Read u (π.proj r) A) (i : Option BCode.U) :
    (norm (SmallName.map π.send ∘ u) A i =ᴮ Pass.rise π (u i)).atCond r := by
  have m := A.mu.trans (A.ab.trans A.bc)
  have n := (Syntax.small_omega.trans m).trans h.size
  apply eq_flip
  exact norm_eq (u := SmallName.map π.send ∘ u) (p := r) (A := A) ((Pass.ordinal top π _ ω n).mpr h.first)
    ((Pass.ordinal top π _ A.c h.size).mpr h.c)
    ((Pass.ordinal top π _ A.a ((A.ab.trans A.bc).trans h.size)).mpr h.a)
    ((Pass.ordinal top π _ A.b (A.bc.trans h.size)).mpr h.b) i

end Filter

end
end PaperII.CHSecond
