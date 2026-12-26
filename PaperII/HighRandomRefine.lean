import PaperII.HighRandomCodes

/-! # Compression of supports by countable traces -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}

variable {I : Type}

theorem bound_reads [Nonempty X] [Countable I] (t : Local.Traces P)
    (n : I → Mix.Name P X) (p : P) :
    ∃ q ≤ p, ∃ S : Set X, S.Countable ∧ ∀ᶠ G in generic q, ∀ i, read (n i) G ∈ S := by
  let D (i : I) := {p | ∃ x, ((n i).val x).atCond p}
  obtain ⟨q,l,T,c,h⟩ := t I inferInstance D (fun i => (n i).total) p
  let u (i : I) (r : P) := if b : ∃ x, ((n i).val x).atCond r then b.choose else Classical.arbitrary X
  let S := ⋃ i, u i '' T
  refine ⟨q,l,S,countable_iUnion fun i => c.image _,eventually_countable_forall.mpr fun i => ?_⟩
  apply local_generic
  intro r k
  obtain ⟨x,m,⟨y,w⟩,z,a,b⟩ := h i r k
  have g : ((n i).val (u i x)).atCond x := by
    have e : ∃ y, ((n i).val y).atCond x := ⟨y,w⟩
    unfold u
    rw [dite_eq_left e]
    exact e.choose_spec
  refine ⟨z,a,?_⟩
  filter_upwards [read_at (Value.down _ b g)] with G e
  rw [e]
  exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ m⟩

theorem narrow (t : Local.Traces P) (e : Event P X) (p : P) :
    ∃ q ≤ p, ∃ v : Event P X, Limited v ∧ ∀ᶠ G in generic q, eval v G = eval e G := by
  let _ := cut_nonempty X
  obtain ⟨q,l,S,c,h⟩ := bound_reads t e p
  let u := Classical.arbitrary (Random.Cut X)
  let y (x) := if x ∈ S then x else u
  have a (n) := (located_read (e n)).map y
  let v : Event P X := fun n => (a n).name
  refine ⟨q,l,v,?_,?_⟩
  · apply (c.insert u).mono
    rintro x ⟨n,r,m⟩
    obtain ⟨G,b,d⟩ := ((read_at m).and ((a n).named r)).exists
    rw [← b,d]
    unfold y
    split_ifs with k
    · exact .inr k
    exact mem_insert _ _
  filter_upwards [h,eventually_countable_forall.mpr fun n => (a n).named q] with G b d
  unfold eval
  apply congrArg (Random.fromCuts (J := X))
  funext n
  exact (d n).trans (ite_eq_left (b n))

theorem Track.condition (h : Track f) (t : Local.Traces P) (k : ∀ᶠ G in generic p, f G ≠ ⊥) :
    ∃ a : Cond P X, a.stem ≤ p ∧ ∀ᶠ G in generic a.stem, eval a.event G = f G := by
  obtain ⟨e,w⟩ := h.code
  obtain ⟨q,l,z,n,b⟩ := narrow t e p
  have a := (b.and (w q)).mono fun _ g => g.1.trans g.2
  exact ⟨⟨q,z,n,(a.and (k.filter_mono (generic_mono l))).mono fun _ v =>
    v.1.symm ▸ v.2⟩,l,a⟩

namespace Cond
variable {x y : Cond P X}

theorem compatible (t : Local.Traces P) (k : p ≤ x.stem) (l : p ≤ y.stem)
    (v : ∀ᶠ G in generic p, eval x.event G ⊓ eval y.event G ≠ ⊥) :
    Compatible x y := by
  obtain ⟨a,h,w⟩ := ((track x.event).inf (track y.event)).condition t v
  exact ⟨a,⟨h.trans k,w.mono fun _ e => e.le.trans inf_le_left⟩,
    h.trans l,w.mono fun _ e => e.le.trans inf_le_right⟩

theorem disjoint (t : Local.Traces P) (k : p ≤ x.stem) (l : p ≤ y.stem)
    (n : Incompatible x y) :
    ∀ᶠ G in generic p, eval x.event G ⊓ eval y.event G = ⊥ := by
  have h := ((track x.event).inf (track y.event)).pos.reject (p := p)
    fun _ i v => n (compatible t (i.trans k) (i.trans l) v)
  exact h.mono fun _ v => not_not.mp v

end Cond

end
end PaperII.HighRandom
