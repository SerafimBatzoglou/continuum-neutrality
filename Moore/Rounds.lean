import Moore.Guards

/-!
# Converting ordinal intervals into separated rounds

Use one discarded initial round and N coding rounds. Monotonicity of the
individual height functions on their respective projections is sufficient.
-/
namespace Moore.Reading

open Ordinal

/-- The lower node is covered by the initial interval and the prescribed
coding intervals, each of the latter containing a chosen point. -/
structure Windows {α : Type*} [LinearOrder α] (S : Set α) (N : ℕ)
    (first : α) (lo hi : ℕ → α) : Prop where
  cover : ∀ p ∈ S, p < first ∨ ∃ i < N, lo i ≤ p ∧ p < hi i
  hit : ∀ i < N, ∃ p ∈ S, lo i ≤ p ∧ p < hi i

def post {α : Type*} (S : Set α) (h : α → ℕ) (n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∃ x ∈ S, h x = m}

structure Segments (w : Set ℕ) (N : ℕ) (lo hi : ℕ → ℕ) : Prop where
  cover : ∀ p ∈ w, ∃ i < N, lo i ≤ p ∧ p ≤ hi i
  hit : ∀ i < N, ∃ p ∈ w, lo i ≤ p ∧ p ≤ hi i

theorem Windows.segments {α : Type*} [LinearOrder α] {S T : Set α}
    {N n : ℕ} {first : α} {lo hi : ℕ → α} {h : α → ℕ}
    (W : Windows S N first lo hi) (hsub : S ⊆ T) (hm : MonotoneOn h T)
    (hf : first ∈ T) (hl : ∀ i < N, lo i ∈ T) (hh : ∀ i < N, hi i ∈ T)
    (hcut : h first < n) (hn : ∀ i < N, n ≤ h (lo i)) :
    Segments (post S h n) N (h ∘ lo) (h ∘ hi) := by
  constructor
  · rintro _ ⟨hge,p,hp,rfl⟩
    rcases W.cover p hp with hlt|⟨i,hi,hlo,hhi⟩
    · exact ((hm (hsub hp) hf hlt.le).trans_lt hcut).not_ge hge |>.elim
    · exact ⟨i,hi,hm (hl i hi) (hsub hp) hlo,hm (hsub hp) (hh i hi) hhi.le⟩
  · intro i hi
    obtain ⟨p,hp,hlo,hhi⟩ := W.hit i hi
    have hle := hm (hl i hi) (hsub hp) hlo
    exact ⟨h p,⟨(hn i hi).trans hle,p,hp,rfl⟩,hle,hm (hsub hp) (hh i hi) hhi.le⟩

/-- Each new round starts above both preceding outer endpoints.
The latter two intervals occur in bit order. -/
structure Separated (N : ℕ) (u : ℕ → Bool) (xl xh yl yh zl zh : ℕ → ℕ) : Prop where
  sep : ∀ i < N, ∀ j < N, i < j → max (yh i) (zh i) < xl j
  y : ∀ i < N, xh i < yl i
  z : ∀ i < N, xh i < zl i
  bit : ∀ i < N, if u i then zh i < yl i else yh i < zl i

namespace Separated

variable {x y z : Set ℕ} {N i j : ℕ} {u : ℕ → Bool}
    {xl xh yl yh zl zh : ℕ → ℕ}
    (D : Separated N u xl xh yl yh zl zh)
    (sx : Segments x N xl xh) (sy : Segments y N yl yh) (sz : Segments z N zl zh)

private theorem nonempty {l h : ℕ → ℕ} {w : Set ℕ} (s : Segments w N l h)
    (hi : i < N) : l i ≤ h i := by
  obtain ⟨_,_,hl,hh⟩ := s.hit i hi
  exact hl.trans hh

include D sx in
private theorem identify (hi : i < N) (hj : j < N)
    (h : xh i < max (yh j) (zh j)) (h' : xh j < max (yh i) (zh i)) : i = j := by
  rcases lt_trichotomy i j with hlt|he|hlt
  · exact ((D.sep i hi j hj hlt).not_ge ((nonempty sx hj).trans h'.le)).elim
  · exact he
  · exact ((D.sep j hj i hi hlt).not_ge ((nonempty sx hi).trans h.le)).elim

include D sx sy sz in
def toRounds : Scan.Rounds x y z N u where
  left := xl
  mid := xh
  high i := max (yh i) (zh i)
  sep := D.sep
  xhit := sx.hit
  noX := by
    intro i hi k h1 h2 hk
    obtain ⟨j,hj,h3,h4⟩ := sx.cover k hk
    rcases lt_trichotomy i j with hlt|rfl|hlt
    · exact (D.sep i hi j hj hlt).not_ge (h3.trans h2)
    · exact h1.not_ge h4
    · have h5 := ((D.y j hj).trans_le (nonempty sy hj)).trans_le (le_max_left _ (zh j))
      exact h1.not_ge ((h4.trans h5.le).trans
        ((D.sep j hj i hi hlt).le.trans (nonempty sx hi)))
  yhit := by
    intro i hi
    obtain ⟨p,hp,hl,hh⟩ := sy.hit i hi
    exact ⟨p,hp,(D.y i hi).trans_le hl,hh.trans (le_max_left _ _)⟩
  zhit := by
    intro i hi
    obtain ⟨p,hp,hl,hh⟩ := sz.hit i hi
    exact ⟨p,hp,(D.z i hi).trans_le hl,hh.trans (le_max_right _ _)⟩
  coverY := by
    intro p hp
    obtain ⟨i,hi,hl,hh⟩ := sy.cover p hp
    exact ⟨i,hi,(D.y i hi).trans_le hl,hh.trans (le_max_left _ _)⟩
  coverZ := by
    intro p hp
    obtain ⟨i,hi,hl,hh⟩ := sz.cover p hp
    exact ⟨i,hi,(D.z i hi).trans_le hl,hh.trans (le_max_right _ _)⟩
  order := by
    intro i hi p hp hpm hph q hq hqm hqh
    obtain ⟨j,hj,hpl,hpu⟩ := sy.cover p hp
    obtain ⟨k,hk,hql,hqu⟩ := sz.cover q hq
    have ej := D.identify sx hi hj
      ((hpm.trans_le hpu).trans_le (le_max_left _ _)) (((D.y j hj).trans_le hpl).trans_le hph)
    have ek := D.identify sx hi hk
      ((hqm.trans_le hqu).trans_le (le_max_right _ _)) (((D.z k hk).trans_le hql).trans_le hqh)
    subst j k
    have h := D.bit i hi
    cases e : u i <;> simp [e] at h ⊢ <;> omega

end Separated

noncomputable def rankHeight {c : Ordinal.{0}} (C : LadderTable) (Y : Set c.ToType)
    (k : Ordinal.{0}) (p : c.ToType) : ℕ :=
  height (C (otp Y k)) (otp Y p.toOrd.val)

theorem rankHeight_mono {c k : Ordinal.{0}} {C : LadderTable} {Y : Set c.ToType}
    (hl : LadderAt C (otp Y k)) :
    MonotoneOn (rankHeight C Y k) (proj Y k) := by
  intro x hx y hy hxy
  have hle : x.toOrd.val ≤ y.toOrd.val := (ToType.mk.symm.le_iff_le).mpr hxy
  have hle' : otp Y x.toOrd.val ≤ otp Y y.toOrd.val :=
    type_mono (fun _ h => ⟨h.1,h.2.trans_le hle⟩ :
      proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)
  apply le_of_not_gt
  intro hgt
  have ht := (lt_height_iff hl.1.monotone (hl.2.2 _ (rank_lt hx)) _).mp hgt
  exact (lt_irrefl _)
    ((lt_height_iff hl.1.monotone (hl.2.2 _ (rank_lt hy)) _).mpr (ht.trans_le hle'))

theorem Windows.heights {c k : Ordinal.{0}} {C : LadderTable} {X Y : Set c.ToType}
    {N n : ℕ} {first : c.ToType} {lo hi : ℕ → c.ToType}
    (W : Windows (proj X k) N first lo hi) (hsub : X ⊆ Y) (lad : LadderAt C (otp Y k))
    (hf : first ∈ proj Y k) (hl : ∀ i < N, lo i ∈ proj Y k) (hh : ∀ i < N, hi i ∈ proj Y k)
    (hcut : rankHeight C Y k first < n) (hn : ∀ i < N, n ≤ rankHeight C Y k (lo i)) :
    Segments (imageHeights C X Y k n) N (rankHeight C Y k ∘ lo) (rankHeight C Y k ∘ hi) :=
  W.segments (T := proj Y k) (fun _ h => ⟨hsub h.1,h.2⟩) (rankHeight_mono lad) hf hl hh hcut hn

end Moore.Reading
