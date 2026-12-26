import PaperII.HighRandomJoins

/-! # Uniform names for approximations -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}

open scoped symmDiff

theorem choose_name [Nonempty Y] {R : Y → Point P → Prop}
    (s : ∀ p, ∃ q ≤ p, ∃ y, ∀ᶠ G in generic q, R y G) :
    ∃ n : Mix.Name P Y, ∀ p, ∀ᶠ G in generic p, R (read n G) G := by
  obtain ⟨B,k,t,d⟩ := antichain {q | ∃ y, ∀ᶠ G in generic q, R y G}
  choose y h using fun b : B => show ∃ y, ∀ᶠ G in generic b.val, R y G from k b.property
  obtain ⟨n,w⟩ := HighPath.Named.together (Classical.arbitrary Y) (fun b : B => b.val)
    (fun b c v => Subtype.ext (by_contra fun z => t b.property c.property z v))
    (fun b => Mix.Name.pure (y b))
  refine ⟨n,fun p => local_generic ?_⟩
  intro q _
  obtain ⟨r,i,l⟩ := s q
  obtain ⟨b,a,x,j,m⟩ := d r l
  let z : B := ⟨b,a⟩
  have v : (n.val (y z)).atCond x := (w z x m _).mpr rfl
  refine ⟨x,j.trans i,?_⟩
  filter_upwards [read_at v,(h z).filter_mono (generic_mono m)] with G e l
  rwa [e]

def cutEvent (t : Random.Cut X) : Random.Event X :=
  Random.event (Random.cube X) (Random.panel t)

theorem estimate {A B} (r : Random.Represents a A) (s : Random.Represents b B) :
    (Random.cube X).real (A ∆ B) ≤ vol (a \ b) + vol (b \ a) := by
  rw [_root_.sdiff_eq,_root_.sdiff_eq,symmDiff_def,
    vol_eq (r.inf s.compl),vol_eq (s.inf r.compl),← Set.sdiff_eq,← Set.sdiff_eq]
  exact measureReal_union_le _ _

theorem cut_close (a : Random.Event X) (d : 0 < ε) :
    ∃ t, Near ε a (cutEvent t) := by
  obtain ⟨A,k⟩ := Random.realize a
  obtain ⟨t,b⟩ := Random.some_panel k.1 (ENNReal.ofReal_pos.mpr d)
  have e := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr b
  rw [ENNReal.toReal_ofReal d.le,← measureReal_def,symmDiff_def] at e
  have m : Random.Represents (cutEvent t) (Random.panel t) :=
    Random.event_rep _ (Random.panel_meas t)
  refine ⟨t,?_,?_⟩
  · rw [_root_.sdiff_eq,vol_eq (k.inf m.compl),← Set.sdiff_eq]
    exact (measureReal_mono subset_union_right).trans_lt e
  rw [_root_.sdiff_eq,vol_eq (m.inf k.compl),← Set.sdiff_eq]
  exact (measureReal_mono subset_union_left).trans_lt e

def precision (n : ℕ) : ℝ := (1/2:ℝ)^n / 2

theorem positive (n : ℕ) : 0 < precision n := by unfold precision; positivity

theorem limit {t : ℕ → Random.Cut X} (k : ∀ n, Near (precision n) (cutEvent (t n)) a) :
    Random.fromCuts t = a := by
  obtain ⟨A,v⟩ := Random.realize a
  have b (n : ℕ) : Random.cube X (Random.panel (t n) ∆ A) ≤ (1/2:ℝ≥0∞)^n := by
    have r : Random.Represents (cutEvent (t n)) (Random.panel (t n)) :=
      Random.event_rep _ (Random.panel_meas _)
    have l := (estimate r v).trans (add_le_add (k n).1.le (k n).2.le)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    simpa [precision,measureReal_def] using l
  have fin : ∑' n, Random.cube X (Random.panel (t n) ∆ A) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (g := fun n : ℕ => (1/2:ℝ≥0∞)^n) b)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num : (1/2:ℝ≥0∞) < 1)).ne'
  apply ((Random.from_rep t).eq v).mpr
  filter_upwards [ae_eventually_notMem fin] with x e
  obtain ⟨n,l⟩ := eventually_atTop.mp e
  constructor
  · intro b
    obtain ⟨i,u⟩ := mem_iUnion.mp b
    by_contra z
    exact l (max n i) (le_max_left ..) (.inl ⟨mem_iInter.mp u ⟨_,le_max_right n i⟩,z⟩)
  intro b
  exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun k =>
    Classical.byContradiction fun z => l _ k.property (.inr ⟨b,z⟩)⟩

namespace Track

theorem approx (h : Track f) (d : 0 < ε) :
    let _ := cut_nonempty X
    ∃ n : Mix.Name P (Random.Cut X), ∀ p, ∀ᶠ G in generic p,
      Near ε (cutEvent (read n G)) (f G) := by
  intro
  apply choose_name (R := fun t G => Near ε (cutEvent t) (f G))
  intro p
  obtain ⟨q,l,a,k⟩ := h _ (half_pos d) p
  obtain ⟨v,t⟩ := cut_close a (half_pos d)
  refine ⟨q,l,v,?_⟩
  filter_upwards [k] with G m
  simpa only [add_halves] using (m.trans t).symm

theorem code (h : Track f) : ∃ e : Event P X, ∀ p, ∀ᶠ G in generic p, eval e G = f G := by
  let _ := cut_nonempty X
  choose e m using fun n => h.approx (positive n)
  refine ⟨e,fun p => ?_⟩
  filter_upwards [eventually_countable_forall.mpr fun n => m n p] with G k
  exact limit (t := fun n => read (e n) G) k

end Track

end
end PaperII.HighRandom
