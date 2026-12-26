import PaperII.HighRandomVolume
import PaperII.HighRandomLocal

/-! # Approximation by ground events

A family is tracked if below every prefix condition, at every positive
precision, some further condition puts it within that precision of a
single ground event. All probability tests are locally decided.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}


def Track (f : Point P → Random.Event X) :=
  ∀ ε : ℝ, 0 < ε → ∀ p : P, ∃ q ≤ p, ∃ a, ∀ᶠ G in generic q, Near ε (f G) a

theorem Located.track (h : Located f) : Track f := by
  intro ε v p
  obtain ⟨q,l,x,e⟩ := h p
  exact ⟨q,l,x,e.mono fun G u => by rw [u]; exact Near.refl v _⟩

namespace Track

theorem const (a : Random.Event X) : Track (fun _ : Point P => a) :=
  fun _ v _ => ⟨_,le_rfl,a,Eventually.of_forall fun _ => Near.refl v _⟩

theorem congr (h : Track f) (l : ∀ p, ∀ᶠ G in generic p, g G = f G) : Track g := by
  intro ε v p
  obtain ⟨q,k,x,e⟩ := h ε v p
  exact ⟨q,k,x,(e.and (l q)).mono fun _ y => y.2.symm ▸ y.1⟩

theorem compl (h : Track f) : Track (fun G => (f G)ᶜ) := by
  intro ε v p
  obtain ⟨q,k,x,e⟩ := h ε v p
  exact ⟨q,k,xᶜ,e.mono fun _ y => y.compl⟩

theorem sup (h : Track f) (k : Track g) : Track (fun G => f G ⊔ g G) := by
  intro ε v p
  obtain ⟨q,l,x,e⟩ := h _ (half_pos v) p
  obtain ⟨r,i,y,t⟩ := k _ (half_pos v) q
  refine ⟨r,i.trans l,x ⊔ y,?_⟩
  filter_upwards [e.filter_mono (generic_mono i),t] with G a b
  simpa only [add_halves] using a.sup b

theorem inf (h : Track f) (k : Track g) : Track (fun G => f G ⊓ g G) := by
  simpa only [compl_sup,compl_compl] using (h.compl.sup k.compl).compl

theorem diff (h : Track f) (k : Track g) : Track (fun G => f G \ g G) := by
  simp only [_root_.sdiff_eq]
  exact h.inf k.compl

theorem bound (h : Track f) (v : ∀ q ≤ p, ¬∀ᶠ G in generic q, ε < vol (f G)) :
    ∀ᶠ G in generic p, vol (f G) ≤ ε := by
  have step (δ : ℝ) (d : 0 < δ) : ∀ᶠ G in generic p, vol (f G) ≤ ε + δ := by
    apply local_generic
    intro q l
    obtain ⟨r,i,x,t⟩ := h _ (half_pos d) q
    have b : vol x ≤ ε + δ / 2 := by
      by_contra! z
      apply v _ (i.trans l)
      filter_upwards [t] with G a
      linarith only [vol_bound x (f G),a.2,z]
    refine ⟨r,i,?_⟩
    filter_upwards [t] with G a
    linarith only [vol_bound (f G) x,a.1,b]
  have c (n : ℕ) := step (1 / (n+1)) (by positivity)
  filter_upwards [eventually_countable_forall.mpr c] with G a
  by_contra! z
  obtain ⟨n,u⟩ := exists_nat_one_div_lt (sub_pos.mpr z)
  linarith only [u,a n]

theorem gt (h : Track f) (ε : ℝ) : Located (fun G => ε < vol (f G)) := by
  apply located_iff.mpr
  intro p
  by_cases k : ∃ q ≤ p, ∀ᶠ G in generic q, ε < vol (f G)
  · obtain ⟨q,l,u⟩ := k
    exact ⟨q,l,.inl u⟩
  exact ⟨p,le_rfl,.inr ((h.bound (fun q l t => k ⟨q,l,t⟩)).mono fun _ y => y.not_gt)⟩

theorem pos (h : Track f) : Located (fun G => f G ≠ ⊥) := by
  simpa only [vol_pos] using h.gt 0

theorem le (h : Track f) (k : Track g) : Located (fun G => f G ≤ g G) := by
  simpa only [not_not,sdiff_eq_bot_iff] using (h.diff k).pos.neg

theorem lt (h : Track f) (ε : ℝ) : Located (fun G => vol (f G) < ε) := by
  have e (G) : vol (f G) < ε ↔ ∃ n : ℕ, ¬ (ε - 1/(n+1) < vol (f G)) := by
    constructor
    · intro l
      obtain ⟨n,k⟩ := exists_nat_one_div_lt (sub_pos.mpr l)
      exact ⟨n,by linarith⟩
    rintro ⟨n,v⟩
    have u : 0 < (1:ℝ)/(n+1) := by positivity
    linarith
  simp only [e]
  exact Located.some (fun _ => (h.gt _).neg)

theorem union {I : Type} {F : I → Point P → Random.Event X}
    (h : ∀ i, Track (F i)) (s : Finset I) :
    Track (fun G => ⨆ i : s, F i.val G) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (P := P) (⊥ : Random.Event X))
  | @insert i s _ u =>
    simp only [iSup_subtype,Finset.mem_insert,iSup_or,iSup_iSup_eq_left,iSup_sup_eq]
    simpa only [iSup_subtype] using (h i).sup u

end Track

end
end PaperII.HighRandom
