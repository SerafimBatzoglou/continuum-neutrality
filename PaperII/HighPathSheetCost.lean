import PaperII.HighPathSheets

/-!
# The probability budget at a labelled trial

Charge the union of the comparison events, so the budget
is directly a finite Boolean-algebra estimate.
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

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {L D E : Sheet} {B : Family P Sheet}

def charged (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (v u : Chip) (G : Point P) :=
  if u.2 = v.2 ∧ numberNodes u.1 < numberNodes v.1 then
    val t (bond T W u.1 v.1) G ⊔ val t (bond T W v.1 u.1) G
  else ⊥

def load (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (D : Sheet) (v : Chip) (G : Point P) := ⨆ u : D, charged t T W v u.val G

def Unique (D : Sheet) :=
  ∀ u ∈ D, ∀ v ∈ D, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2

def Slack (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (D : Sheet) (ε : ℝ) (G : Point P) :=
  ∀ v ∈ D, vol (load t T W D v G) < budget v.2.1 - D.card * ε

def Sound (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (p : P) (D : Sheet) := Unique D ∧ ∀ᶠ G in generic p, Slack t T W D 0 G

theorem tracked (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (D : Sheet) (v : Chip) : Track (load t T W D v) := by
  apply Track.union (F := charged t T W v)
  intro u
  unfold charged
  split
  · exact (depicts t _).tracked.sup (depicts t _).tracked
  exact Track.const _

theorem locate (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (D : Sheet) (ε : ℝ) : Located (Slack t T W D ε) := by
  have e : Slack t T W D ε = fun G =>
      ∀ v : D, vol (load t T W D v.val G) < budget v.val.2.1 - D.card * ε :=
    funext fun _ => propext ⟨fun h i => h i i.property,fun h i l => h ⟨i,l⟩⟩
  rw [e]
  exact Located.all fun v => (tracked t T W D v.val).lt _

theorem room {G : Point P} (h : Slack t T W D 0 G) : ∃ n, Slack t T W D (budget n) G := by
  by_cases k : D.Nonempty
  · let d (v : Chip) := budget v.2.1 - vol (load t T W D v G)
    obtain ⟨v,m,b⟩ := D.exists_min_image d k
    have l : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr k
    have z : 0 < d v := sub_pos.mpr (by simpa using h v m)
    obtain ⟨n,e⟩ := exists_nat_one_div_lt (div_pos z l)
    refine ⟨n,fun x i => ?_⟩
    have y : D.card * budget n < d x := ((lt_div_iff₀' l).mp e).trans_le (b x i)
    unfold d at y
    linarith
  exact ⟨0,fun _ m => (k ⟨_,m⟩).elim⟩

theorem Sound.slack (h : Sound t T W p D) :
    ∃ q ≤ p, ∃ n, ∀ᶠ G in generic q, Slack t T W D (budget n) G := by
  by_contra k
  have no (n : ℕ) := (locate t T W D (budget n)).reject
    (p := p) (fun q l e => k ⟨q,l,n,e⟩)
  obtain ⟨G,v,z⟩ := (h.2.and (eventually_countable_forall.mpr no)).exists
  obtain ⟨n,m⟩ := room v
  exact z n m

theorem Sound.down (h : Sound t T W p D) (l : q ≤ p) : Sound t T W q D :=
  ⟨h.1,h.2.filter_mono (generic_mono l)⟩

theorem Sound.regular (h : ∀ q ≤ p, ∃ r ≤ q, Sound t T W r D) : Sound t T W p D := by
  obtain ⟨_,_,w⟩ := h p le_rfl
  refine ⟨w.1,local_generic ?_⟩
  intro q l
  obtain ⟨r,k,z⟩ := h q l
  exact ⟨r,k,z.2⟩

theorem volume_add (s : Finset I) (f : I → Neutral.Random.Event Y)
    (k : ∀ i ∈ s, vol (f i) ≤ ε) : vol (⨆ i : s, f i.val) ≤ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s m ih =>
    have e : (⨆ j : ↥(insert i s), f j.val) = (⨆ j : s, f j.val) ⊔ f i := by
      simp only [iSup_subtype,Finset.mem_insert,iSup_or,iSup_iSup_eq_left,iSup_sup_eq,sup_comm]
    rw [e,Finset.card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (vol_union ..).trans (add_le_add (ih (fun j n => k j (Finset.mem_insert_of_mem n)))
      (k i (Finset.mem_insert_self ..)))

theorem limit (e : 0 < ε) (b : ∀ᶠ G in generic p, Slack t T W D ε G)
    (l : D.card = E.card) (a : Fits t T W ε p E D) (v : Chip) (m : v ∈ D) :
    ∀ᶠ G in generic p, vol (load t T W (D ∪ E) v G) < budget v.2.1 := by
  let F := E \ D
  have each (u : F) : ∀ᶠ G in generic p, vol (charged t T W v u.val G) ≤ ε := by
    obtain ⟨k,i⟩ := Finset.mem_sdiff.mp u.property
    unfold charged
    split
    · rename_i h
      exact ((a _ k i v m).2.resolve_left h.2.not_gt).mono fun _ e => e.le
    exact Eventually.of_forall fun _ => by simpa using e.le
  filter_upwards [b,eventually_countable_forall.mpr each] with G k o
  have u : load t T W (D ∪ E) v G ≤ load t T W D v G ⊔ load t T W F v G := by
    apply iSup_le
    intro z
    by_cases j : z.val ∈ D
    · exact le_sup_of_le_left (le_iSup (fun x : D => charged t T W v x G) ⟨_,j⟩)
    have g := (Finset.mem_union.mp z.property).resolve_left j
    exact le_sup_of_le_right (le_iSup (fun x : F => charged t T W v x G)
      ⟨_,Finset.mem_sdiff.mpr ⟨g,j⟩⟩)
  have r : vol (load t T W F v G) ≤ D.card * ε := by
    apply (volume_add F (fun u => charged t T W v u G) (fun u i => o ⟨u,i⟩)).trans
    rw [l]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.sdiff_subset : F ⊆ E))) e.le
  exact ((vol_mono u).trans (vol_union _ _)).trans_lt
    ((add_le_add_right r _).trans_lt (lt_sub_iff_add_lt.mp (k v m)))

theorem unite (e : 0 < ε) (d : Unique D) (g : Unique E)
    (b : ∀ᶠ G in generic p, Slack t T W D ε G) (c : ∀ᶠ G in generic p, Slack t T W E ε G)
    (l : D.card = E.card) (a : Fits t T W ε p E D) (h : Fits t T W ε p D E) :
    Sound t T W p (D ∪ E) := by
  constructor
  · intro i k j m r z
    rcases Finset.mem_union.mp k with k|k <;> rcases Finset.mem_union.mp m with m|m
    · exact d i k j m r z
    · by_cases n : i ∈ E
      · exact g i n j m r z
      exact ((h i k n j m).1 r).elim
    · by_cases n : i ∈ D
      · exact d i n j m r z
      exact ((a i k n j m).1 r).elim
    exact g i k j m r z
  have bound (v : ↥(D ∪ E)) :
      ∀ᶠ G in generic p, vol (load t T W (D ∪ E) v.val G) < budget v.val.2.1 := by
    rcases Finset.mem_union.mp v.property with k|k
    · exact limit e b l a _ k
    simpa only [Finset.union_comm E D] using limit e c l.symm h v.val k
  filter_upwards [eventually_countable_forall.mpr bound] with G k
  exact fun v m => by simpa using k ⟨v,m⟩

end Rain

end
end PaperII.HighPath
