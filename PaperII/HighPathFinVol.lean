import PaperII.HighPathJudge
import PaperII.HighPathCopy
import PaperII.HighRandomChain

/-!
# Finite probability budgets for disjoint witnesses
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}   
  

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

theorem weighted {f g : Point P → Neutral.Random.Event Y} (a : Track f) (b : Track g)
    (e : 0 < ε) :
    Located (fun G => ε * vol (f G) < vol (g G)) := by
  have h (G) : ε * vol (f G) < vol (g G) ↔ ∃ r : ℚ, vol (f G) < r / ε ∧ r < vol (g G) := by
    constructor
    · intro l
      obtain ⟨r,m,n⟩ := exists_rat_btwn l
      exact ⟨r,(lt_div_iff₀' e).mpr m,n⟩
    exact fun ⟨r,m,n⟩ => ((lt_div_iff₀' e).mp m).trans n
  simp only [h]
  exact Located.some (fun r => ((a.lt (r/ε)).pair (b.gt r)).map fun z => z.1 ∧ z.2)

theorem add_volume (s : Finset I) (f : I → Neutral.Random.Event Y)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⊓ f j = ⊥) :
    vol (⨆ i : s, f i.val) = ∑ i ∈ s, vol (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have z : f i ⊓ (⨆ j : s, f j.val) = ⊥ := by
      rw [inf_iSup_eq]
      exact le_bot_iff.mp (iSup_le fun j => (d i (by simp) j.val
        (Finset.mem_insert_of_mem j.property) (fun e => h (e ▸ j.property))).le)
    have e : (⨆ j : ↥(insert i s), f j.val) = (⨆ j : s, f j.val) ⊔ f i := by
      simp only [iSup_subtype,Finset.mem_insert,iSup_or,iSup_iSup_eq_left,iSup_sup_eq,sup_comm]
    rw [e,vol_sup,(disjoint_iff.mpr z).sdiff_eq_left,Finset.sum_insert h,add_comm]
    exact congrArg (vol (f i) + ·) (ih (fun _ a _ b =>
      d _ (Finset.mem_insert_of_mem a) _ (Finset.mem_insert_of_mem b)))

theorem portion (s : Finset I) (f : I → Neutral.Random.Event Y)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⊓ f j = ⊥)
    (c : 0 ≤ δ) (a : Neutral.Random.Event Y)
    (k : ∀ i ∈ s, vol (f i ⊓ a) ≤ δ * vol (f i)) :
    vol a ≤ δ + (1 - vol (⨆ i : s, f i.val)) := by
  let b := ⨆ i : s, f i.val
  have z : vol (b ⊓ a) ≤ δ := by
    unfold b
    rw [iSup_inf_eq,add_volume s (fun i => f i ⊓ a) (by
      intro i l j m n
      exact le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq (d i l j m n)))]
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.mul_sum,← add_volume s f d]
    exact mul_le_of_le_one_right c (vol_one _)
  have u := vol_diff a b
  have v := vol_diff (⊤ : Neutral.Random.Event Y) b
  rw [top_inf_eq] at v
  rw [inf_comm] at u
  linarith only [u,v,z,vol_one (⊤ : Neutral.Random.Event Y),
    vol_mono (sdiff_le_sdiff_right (show a ≤ ⊤ from le_top) (c := b))]

theorem full (t : Traces P) (p : P) (B : Set (Cond P Y))
    (d : ∀ r : Cond P Y, r.stem ≤ p → ∃ b ∈ B, Compatible r b)
    (e : 0 < ε) :
    ∃ q ≤ p, ∃ s : Finset B, ∀ᶠ G in generic q, 1 - ε < vol (⨆ j : s, j.val.val.view G) := by
  obtain ⟨q,l,S,c,h⟩ := reduce (F := fun i : B => i.val.view) t (fun i => i.val.seen) p
  have := c.to_subtype
  let f (G : Point P) := ⨆ i : S, i.val.val.view G
  have k : Track f := Track.iSup (F := fun i : S => i.val.val.view) fun i => i.val.val.seen
  have u : ∀ᶠ G in generic q, f G = ⊤ := by
    have y := k.compl.pos
    have z : ∀ᶠ G in generic q, ¬(f G)ᶜ ≠ ⊥ := by
      apply y.reject
      intro a n m
      obtain ⟨r,o,w⟩ := k.compl.condition t m
      obtain ⟨b,j,s,i,g⟩ := d r ((o.trans n).trans l)
      obtain ⟨G,v,α,β,γ,δ,η⟩ := (s.pos.and ((Cond.event_le i).and
        ((w.filter_mono (generic_mono i.1)).and ((Cond.event_le g).and
        ((b.view_eq g.1).and ((h ⟨b,j⟩).filter_mono
          (generic_mono (i.1.trans (o.trans n))))))))).exists
      exact v (le_bot_iff.mp ((le_inf (γ.trans (δ.ge.trans η)) (α.trans_eq β)).trans_eq
        (inf_compl_eq_bot (a := f G))))
    simpa only [not_not,compl_eq_bot] using z
  by_contra no
  have low (s : Finset B) : ∀ᶠ G in generic q, vol (⨆ j : s, j.val.val.view G) ≤ 1 - ε :=
    (Track.union (F := fun i : B => i.val.view) (fun i => i.val.seen) s).bound
      (fun r m x => no ⟨r,m.trans l,s,x⟩)
  have ll (s : Finset S) : ∀ᶠ G in generic q, vol (⨆ j : s, j.val.val.val.view G) ≤ 1 - ε := by
    filter_upwards [low (s.image Subtype.val)] with G b
    refine (vol_mono (iSup_le fun j => ?_)).trans b
    exact le_iSup (fun z : ↥(s.image Subtype.val) => z.val.val.view G)
      ⟨_,Finset.mem_image_of_mem _ j.property⟩
  obtain ⟨G,m,n⟩ := (u.and (eventually_countable_forall.mpr ll)).exists
  have w : vol (f G) = 1 := by
    rw [m,vol_eq (Neutral.Random.Represents.top _),MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ,ENNReal.toReal_one]
  unfold f at w
  rw [vol_finite] at w
  obtain ⟨s,a⟩ := exists_lt_of_lt_ciSup ((sub_lt_self (1 : ℝ) e).trans_eq w.symm)
  exact a.not_ge (n s)

end Rain

end
end PaperII.HighPath
