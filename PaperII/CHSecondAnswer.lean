import PaperII.CHSecondPass
import Neutral.Widths

/-! # Literal B answers from a single sparse-writing task -/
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
theorem narrow (Y : Data Q) (sz : #Q < θ) (sm : A.c < θ.ord) (r : Q) :
    ∃ q ≤ r, ∃ w : BCode.E → SmallName θ Q, (∀ i, Narrow (w i)) ∧
      ∀ i, (put A Y i =ᴮ (w i).interpretation).atCond q := by
  have t := (aleph0_lt_aleph_one.trans big).le
  have l : (Order.succ A.c).card < θ := lt_ord.mp ((isSuccLimit_ord t).succ_lt sm)
  let κ := max ℵ₁ (max #Q (Order.succ A.c).card)
  have a : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans (le_max_left _ _)
  have d : #Q ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have g : (Order.succ A.c).card ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  exact CHFirst.narrow_tuple (put A Y) a d (max_lt big (max_lt sz l))
    (fun _ => write_packed a g _ _) r

include top in
theorem given (sz : #Q < θ) (h : Read u (π.proj r) A) (Y : Data Q)
    (m : (eval (join (reindex π.map (inputs u)) Y) (values A.a A.b A.c) BCode.reply).atCond r) :
    ∃ q ≤ r, ∃ w : BCode.E → SmallName θ Q, (∀ i, Narrow (w i)) ∧
      SmallName.check BCode.b.sentence.matrix
        (layout big BCode.b (π.send t) (SmallName.map π.send ∘ u) w) q := by
  obtain ⟨q,k,w,n,e⟩ := narrow big Y sz h.size r
  refine ⟨q,k,w,n,?_⟩
  rw [← check_value]
  let v := SmallName.map π.send ∘ u
  erw [layout_eq (u := v) big (Pass.high top π)]
  let f := env (SmallName.interpretation ∘ v) (SmallName.interpretation ∘ w)
  have g : (truth (BCode.reply.compile BCode.slot) f).atCond q := by
    have z : (truth (BCode.reply.compile BCode.slot) (final v A Y)).atCond r := by
      rw [compile typedReply (post_sync top π u A h.size Y)]
      exact m
    apply truth_subst _ (Value.down _ k z)
    rintro (_|(i|i))
    · exact eq_refl _ _
    · exact Value.down _ k (raised top π h i)
    exact e i
  change (truth ((Matrix.omega (BCode.slot 1)).imp
    ((BCode.guardB.imp BCode.reply).compile BCode.slot)) f).atCond q
  rw [truth_imp,Bounded.Test.compile,truth_imp]
  exact (imp_at ..).mpr fun _ l _ => (imp_at ..).mpr fun _ j _ => Value.down _ (j.trans l) g

include top in
theorem answer (szP : #P < θ) (szQ : #Q < θ) (ready : Ready BCode.b u)
    {tot : Total P} (serves : ((request u).task tot).Served π.map) :
    Long.Answer big BCode.b (π.send t) (SmallName.map π.send ∘ u) := by
  intro r
  by_cases g : ∃ q ≤ π.proj r, (omega u).atCond q ∧ (guard u).atCond q
  · obtain ⟨p,l,o,h⟩ := g
    obtain ⟨q,k,A,a⟩ := extract big szP ready o h
    obtain ⟨s,j,b⟩ := π.lift r q (k.trans l)
    have v : Read u (π.proj s) A := b.symm ▸ a
    obtain ⟨Y,m⟩ := Request.replies (decodes u) serves (r := s) (A := A) v
    obtain ⟨z,d,y,e,f⟩ := given big top π szQ v Y m
    exact ⟨z,d.trans j,y,e,f⟩
  let v : BCode.E → SmallName θ P := fun _ => ordName big t ω₁ le_rfl
  refine ⟨r,le_rfl,SmallName.map π.send ∘ v,fun i => (narrow_ord big t ω₁ le_rfl).map _,?_⟩
  erw [layout_map (u := u) big π v,π.check_iff]
  exact default_reply big top _ g

include top in
theorem step (szP : #P < θ) (ready : Ready BCode.b u) (tot : Total P)
    (e : Mix.Coding ((request u).task tot).system E) (szQ : #(P × Option E) < θ) :
    let _ := e.order
    Long.Answer big BCode.b (Task.proj e |>.send t) (SmallName.map (Task.proj e).send ∘ u) := by
  let _ := e.order
  exact answer (u := u) big top (Task.proj e) szP szQ ready (Task.serves_now e tot)

end Filter

end
end PaperII.CHSecond
