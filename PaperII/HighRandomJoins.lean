import PaperII.HighRandomTrack

/-! # Countable joins and the finite approximation of arbitrary unions -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}

variable {I : Type} {F : I → Point P → Random.Event X}

def part (F : I → Point P → Random.Event X) (s : Finset I) (G : Point P) :=
  ⨆ i : s, F i.val G

omit [Preorder P] in
theorem part_mono {s t : Finset I} (h : s ⊆ t) (G : Point P) :
    part F s G ≤ part F t G :=
  iSup_le fun i => le_iSup (fun j : t => F j.val G) ⟨i.val,h i.property⟩

theorem exhaust (h : ∀ i, Track (F i)) (p : P) (d : 0 < ε) :
    ∃ q ≤ p, ∃ s : Finset I, ∀ t : Finset I, ∀ᶠ G in generic q,
      vol (part F t G) ≤ vol (part F s G) + ε := by
  let B := {r : ℝ | ∃ q ≤ p, ∃ s : Finset I, ∀ᶠ G in generic q, r < vol (part F s G)}
  have ne : B.Nonempty := ⟨-1,p,le_rfl,∅,Eventually.of_forall fun _ =>
    lt_of_lt_of_le (by norm_num) (vol_nonneg _)⟩
  have upper : BddAbove B := by
    refine ⟨1,?_⟩
    rintro r ⟨q,_,s,u⟩
    obtain ⟨G,l⟩ := u.exists
    exact l.le.trans (vol_one _)
  obtain ⟨r,⟨q,l,s,m⟩,b⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup B) (half_pos d))
  refine ⟨q,l,s,?_⟩
  intro t
  have v : ∀ᶠ G in generic p, vol (part F t G) ≤ sSup B + ε/2 := by
    apply (Track.union h t).bound
    intro x k a
    exact (lt_add_of_pos_right _ (half_pos d)).not_ge
      (le_csSup upper (show sSup B + ε/2 ∈ B from ⟨x,k,t,a⟩))
  filter_upwards [m,v.filter_mono (generic_mono l)] with G a u
  linarith only [u,a,b]

omit [Preorder P] in
theorem part_le (F : I → Point P → Random.Event X) (s : Finset I) (G : Point P) :
    part F s G ≤ ⨆ i, F i G :=
  iSup_le fun i => le_iSup (fun j => F j G) i.val

namespace Track

theorem iSup [Countable I] (h : ∀ i, Track (F i)) :
    Track (fun G => ⨆ i, F i G) := by
  intro ε d p
  have d' := half_pos (half_pos d)
  obtain ⟨q,l,s,b⟩ := exhaust h p d'
  obtain ⟨r,i,x,v⟩ := Track.union h s _ (half_pos d) q
  refine ⟨r,i.trans l,x,?_⟩
  filter_upwards [(eventually_countable_forall.mpr b).filter_mono (generic_mono i),v] with G y w
  let u := ⨆ i, F i G
  have m : vol u ≤ vol (part F s G) + ε/2/2 := by
    rw [show u = ⨆ i, F i G from rfl,vol_finite]
    exact ciSup_le y
  have n : Near (ε/2) u (part F s G) := by
    have z := vol_diff u (part F s G)
    have l : part F s G ≤ u := part_le _ _ _
    rw [inf_eq_right.mpr l] at z
    exact ⟨by linarith only [m,z,d],by rw [vol_iff.mpr l]; exact half_pos d⟩
  simpa only [add_halves] using n.trans w

theorem iInf [Countable I] (h : ∀ i, Track (F i)) :
    Track (fun G => ⨅ i, F i G) := by
  simpa only [compl_iSup,compl_compl] using
    (Track.iSup (F := fun i G => (F i G)ᶜ) (fun i => (h i).compl)).compl

end Track

theorem track (e : Event P X) : Track (eval e) := by
  let _ := cut_nonempty X
  unfold eval Random.fromCuts
  apply Track.iSup
  intro i
  apply Track.iInf
  intro j
  exact ((located_read (e j.val)).map (fun t => Random.event (Random.cube X)
    (Random.panel t))).track

end
end PaperII.HighRandom
