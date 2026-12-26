import PaperII.HighPathOldNames
import PaperII.HighRandomReduce

/-!
# Linked tags for the named random order on a small cube
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P} {u v : P × X} {a b : X} {κ : K}
  {r s : Cond P Y}

abbrev Tagging (Y : Type) := Neutral.Random.Cut Y ↪ Level

def sign (c : Tagging Y) (r : Cond P Y) (i : Level) :=
  ∃ t, c t = i ∧ ∀ᶠ G in generic r.stem,
    vol (cutEvent t \ eval r.event G) < vol (cutEvent t) / 2

theorem tag (c : Tagging Y) (r : Cond P Y) :
    ∃ s ≤ r, ∃ i, sign c s i := by
  have small : ∃ p ≤ r.stem, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ G in generic p, 4 * ε < vol (eval r.event G) := by
    by_contra k
    have no (n : ℕ) : ∀ᶠ G in generic r.stem,
        vol (eval r.event G) ≤ 4 * (1/(n+1)) :=
      (track r.event).bound (fun x l h => k ⟨x,l,1/(n+1),by positivity,h⟩)
    obtain ⟨G,g,h⟩ := (r.pos.and (eventually_countable_forall.mpr no)).exists
    obtain ⟨n,x⟩ := exists_nat_one_div_lt (show 0 < vol (eval r.event G)/4 from by
      exact div_pos (vol_pos.mpr g) (by norm_num))
    linarith only [h n,x]
  obtain ⟨p,l,ε,d,a⟩ := small
  let _ := cut_nonempty Y
  obtain ⟨n,w⟩ := (track r.event).approx d
  obtain ⟨q,m,t,k⟩ := n.total p
  refine ⟨r.shift (m.trans l),Cond.shift_le _,c t,t,rfl,?_⟩
  change ∀ᶠ G in generic q, vol (cutEvent t \ eval r.event G) < vol (cutEvent t) / 2
  filter_upwards [read_at k,w q,a.filter_mono (generic_mono m)] with G e z b
  rw [e] at z
  unfold Near at z
  obtain ⟨z,w⟩ := z
  linarith! only [d,z,w,vol_bound (eval r.event G) (cutEvent t),b]

theorem linked (t : Traces P) (c : Tagging Y) (k : r.stem = s.stem) {i}
    (e : sign c r i) (d : sign c s i) : Compatible r s := by
  obtain ⟨a,rfl,h⟩ := e
  obtain ⟨b,m,n⟩ := d
  obtain rfl := c.injective m
  apply Cond.compatible t le_rfl k.le
  filter_upwards [h,n.filter_mono (generic_mono k.le)] with G l j
  intro z
  have sub : cutEvent b ≤ (cutEvent b \ eval r.event G) ⊔ (cutEvent b \ eval s.event G) := by
    rw [_root_.sdiff_eq,_root_.sdiff_eq,← inf_sup_left,← compl_inf,z,compl_bot,inf_top_eq]
  linarith only [(vol_mono sub).trans (vol_union _ _),l,j]

def gate (t : Traces P) (c : Tagging Y) : Rectangle.Gate P (Cond P Y) where
  base := Cond.stem
  mono _ _ := Cond.stem_le
  lift r p l := ⟨r.shift l,Cond.shift_le _,rfl⟩
  mark := sign c
  marked := tag c
  lower := by
    rintro r p i ⟨u,k,d⟩ l
    exact ⟨r.shift l,Cond.shift_le _,rfl,u,k,d.filter_mono (generic_mono l)⟩
  linked _ _ _ k e d := linked t c k e d
  thin := relative t

theorem tags (s : #Y ≤ ℵ₁) : Nonempty (Tagging Y) :=
  (Cardinal.le_def ..).mp ((Neutral.Random.cut_size s).trans_eq level_card.symm)

end Rain

end
end PaperII.HighPath
