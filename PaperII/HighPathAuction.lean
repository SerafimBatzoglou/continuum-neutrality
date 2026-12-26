import PaperII.HighPathSheetCost

/-!
# The simultaneous trial order is relatively ccc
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

def Strong (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (p : P) (D E : Sheet) :=
  ∀ q ≤ p, Sound t T W q E → E.Nonempty → E ⊆ D ∧ Sound t T W q D

def trial (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) :
    Mix.System P Sheet where
  le D E := {
    atCond p := Strong t T W p D E
    down k a q j := a q (j.trans k)
    regular := by
      intro p d q k s e
      obtain ⟨r,b,h⟩ := d q k
      refine ⟨(h _ le_rfl (s.down b) e).1,Sound.regular ?_⟩
      intro r m
      obtain ⟨u,b,h⟩ := d r (m.trans k)
      exact ⟨u,b,(h _ le_rfl (s.down (b.trans m)) e).2⟩ }
  top := ∅
  high _ _ _ _ _ e := (Finset.not_nonempty_empty e).elim
  refl _ _ _ _ h _ := ⟨Finset.Subset.refl _,h⟩
  trans _ _ _ _ a b q k s e := by
    obtain ⟨i,t⟩ := b q k s e
    obtain ⟨j,h⟩ := a q k t (e.mono i)
    exact ⟨i.trans j,h⟩

theorem subset (a : Sound t T W p D) (h : E ⊆ D) :
    ((trial t T W).le D E).atCond p :=
  fun _ k _ _ => ⟨h,a.down k⟩

theorem cc (t : Traces P) (v : TreeLaw T) (w : Complete T W) :
    CC (trial t T W) := by
  intro A d ant p h
  let B (n : ℕ × ℕ) : Family P Sheet := fun p x => A p x ∧ Unique x ∧ x.card = n.1 ∧
    ∀ᶠ G in generic p, Slack t T W x (budget n.2) G
  have b (n) : Down (B n) := fun _ _ _ l a =>
    ⟨d l a.1,a.2.1,a.2.2.1,a.2.2.2.filter_mono (generic_mono l)⟩
  have z (q) (l : q ≤ p) (x) (a : A q x) : ∃ r ≤ q, ∃ i, B i r x := by
    by_cases c : ∃ r ≤ q, Sound t T W r x
    · obtain ⟨r,k,s⟩ := c
      obtain ⟨u,i,n,y⟩ := s.slack
      exact ⟨u,i.trans k,(x.card,n),d (i.trans k) a,s.1,rfl,y⟩
    push Not at c
    obtain ⟨u,k,y,e,n⟩ := h q l {x} (countable_singleton _)
    exact (n (ant u y x e (d k a) y ((trial t T W).refl y _) fun r j m _ =>
      (c r (j.trans k) m).elim)).elim
  obtain ⟨q,_,n,u⟩ := h.part t b z
  obtain ⟨r,_,x,y,ne,a,m,c,i⟩ := equal_size t v w (budget_pos n.2) u (b n) n.1
    (fun _ _ _ g => g.2.2.1)
  have e := unite (budget_pos n.2) a.2.1 m.2.1 a.2.2.2 m.2.2.2
    (a.2.2.1.trans m.2.2.1.symm) i c
  exact ne (ant r x y a.1 m.1 _ (subset e Finset.subset_union_left)
    (subset e Finset.subset_union_right))

theorem extend (h : Sound t T W p D) (x : Node) (n : ℕ) :
    ∃ E k, Sound t T W p E ∧ D ⊆ E ∧ (x,n,k) ∈ E := by
  by_cases z : ∃ k, (x,n,k) ∈ D
  · exact ⟨_,_,h,Finset.Subset.refl _,z.choose_spec⟩
  obtain ⟨k,e⟩ := (D.finite_toSet.image (fun u => u.2.2)).exists_notMem
  let a : Chip := (x,n,k)
  have diff (v) (l : v ∈ D) : v.2 ≠ a.2 :=
    fun d => e ⟨v,l,congrArg Prod.snd d⟩
  refine ⟨insert a D,k,⟨?_,?_⟩,Finset.subset_insert _ _,Finset.mem_insert_self ..⟩
  · intro u m v o i j
    rcases Finset.mem_insert.mp m with rfl|b <;> rcases Finset.mem_insert.mp o with rfl|c
    · rfl
    · exact (z ⟨v.2.2,by change (a.1,a.2.1,v.2.2) ∈ D; rw [i,j]; exact c⟩).elim
    · exact (z ⟨u.2.2,by change (a.1,a.2.1,u.2.2) ∈ D; rw [← i,← j]; exact b⟩).elim
    exact h.1 _ b _ c i j
  filter_upwards [h.2] with G m
  intro v i
  simp only [mul_zero,sub_zero]
  rcases Finset.mem_insert.mp i with rfl|b
  · have o : load t T W (insert a D) a G = ⊥ := by
      apply le_bot_iff.mp
      apply iSup_le
      rintro ⟨u,j⟩
      rcases Finset.mem_insert.mp j with rfl|d
      · simp [charged]
      exact (ite_eq_right (fun c => diff u d c.1)).le
    rw [o,vol_bot]
    exact budget_pos _
  have y : load t T W (insert a D) v G ≤ load t T W D v G := by
    apply iSup_le
    rintro ⟨u,j⟩
    rcases Finset.mem_insert.mp j with rfl|d
    · simp [charged,(diff v b).symm]
    exact le_iSup (fun u : D => charged t T W v u.val G) ⟨u,d⟩
  exact (vol_mono y).trans_lt (by simpa using m v b)

theorem Sound.sub (h : Sound t T W p D) (k : E ⊆ D) : Sound t T W p E := by
  refine ⟨fun _ i _ j => h.1 _ (k i) _ (k j),?_⟩
  filter_upwards [h.2] with G m
  intro v b
  have c : load t T W E v G ≤ load t T W D v G :=
    iSup_le fun u => le_iSup (fun a : D => charged t T W v a.val G) ⟨_,k u.property⟩
  simpa using (vol_mono c).trans_lt (m _ (k b))

theorem empty (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) (p : P) :
    Sound t T W p ∅ := by
  simp [Sound,Unique,Slack]

end Rain

end
end PaperII.HighPath
