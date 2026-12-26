import PaperII.BCode
import PaperII.CHFirstOrder
import Neutral.CHRules

/-! # Finite words and Boolean tests at a countable limit -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

/-- One test at each limit. The prefix may decide a successful real
as well as the ladder on which to write it. Changing finitely many
words below that limit does not affect the criterion. -/
structure Task (P : Type) [Preorder P] where
  test : I → Writer → Value P
  stable : ∀ d, AtLimit d → ∀ f g : Writer, ∀ F : Set I, F.Finite →
    (∀ i < d, i ∉ F → g i = f i) → test d f ≤ test d g
  solve : ∀ d, AtLimit d → ∀ p : P, ∃ q ≤ p, ∃ L : Ladder d, ∃ z : Word,
    ∀ f : Writer, Writes (f ∘ L.seq) z → (test d f).atCond q

theorem write_many {J : Type} [Countable J] {d : J → I} (inj : Function.Injective d)
    (L : ∀ i, Ladder (d i)) (η : I) (lt : ∀ i, η < d i) (z : J → Word) (f : Writer) :
    ∃ g : Writer, (∀ i < η, g i = f i) ∧ ∀ i, Writes (g ∘ (L i).seq) (z i) := by
  obtain ⟨c,above,unique⟩ := disjoint_tails inj L η lt
  let R (x : I) (p : J × ℕ) := c p.1 ≤ p.2 ∧ (L p.1).seq p.2 = x
  let g : Writer := fun x => if h : ∃ p, R x p then piece (z h.choose.1) h.choose.2 else f x
  have writes (i : J) (n : ℕ) (hn : c i ≤ n) : (g ∘ (L i).seq) n = piece (z i) n := by
    have h : ∃ p, R ((L i).seq n) p := ⟨(i,n),hn,rfl⟩
    obtain ⟨m,e⟩ := h.choose_spec
    have eq := unique _ _ _ _ m hn e
    have pair : h.choose = (i,n) := Prod.ext eq
      ((L i).inc.injective ((congrArg (fun a => (L a).seq h.choose.2) eq.symm).trans e))
    simp only [g,dite_eq_left h,pair,Function.comp_apply]
  refine ⟨g,?_,?_⟩
  · intro i hi
    have no : ¬∃ p, R i p := by
      rintro ⟨⟨j,n⟩,m,e⟩
      exact hi.not_ge ((above j n m).trans_eq e).le
    exact dite_eq_right_iff.mpr (fun u => (no u).elim)
  intro i
  refine ⟨⟨c i,?_⟩,?_⟩
  · intro n hn; rw [writes i n hn]; exact fun _ => rfl
  intro k
  refine ⟨max (c i) (k+1),fun n hn => ?_⟩
  rw [writes i n (max_le_iff.mp hn).1]
  exact (max_le_iff.mp hn).2

namespace Task
variable (T : Task P)

def valid (s : Part) : Value P := ⨅ δ, ⨅ _ : δ ≤ s.top, ⨅ _ : AtLimit δ, T.test δ s.words

theorem valid_at (s : Part) (p : P) :
    (T.valid s).atCond p ↔ ∀ δ ≤ s.top, AtLimit δ → (T.test δ s.words).atCond p := by
  simp only [valid,Value.all_at]

theorem zero (p : P) : (T.valid zeroPart).atCond p := by
  apply (T.valid_at ..).mpr
  intro d l h
  obtain ⟨i,lt⟩ := (Check.limit_iff.mpr h).1
  exact ((CH.minIndex i).not_gt (lt.trans_le l)).elim

theorem cut (l : t ≤ s) : T.valid t ≤ T.valid s := by
  intro p h
  apply (T.valid_at ..).mpr
  intro d b lim
  exact T.stable _ lim _ _ ∅ finite_empty (fun i hi _ => (l.2 i (hi.trans_le b)).symm) p
    ((T.valid_at ..).mp h d (b.trans l.1) lim)

theorem change (w : Writer) (F : Set I) (fin : F.Finite)
    (e : ∀ i < s.top, i ∉ F → w i = s.words i) : T.valid s ≤ T.valid (part s.top w) := by
  intro p h
  apply (T.valid_at ..).mpr
  intro d b lim
  apply T.stable _ lim s.words _ F fin _ p ((T.valid_at ..).mp h d b lim)
  exact fun i l k => (read_part _ _ (l.trans_le b)).trans (e _ (l.trans_le b) k)

theorem length (tot : Total P) (a : (T.valid s).atCond p) (β : I) (l : s.top ≤ β) :
    ∃ q ≤ p, ∃ t ≤ s, t.top = β ∧ (T.valid t).atCond q := by
  let J := {δ : I | s.top < δ ∧ δ ≤ β ∧ AtLimit δ}
  have : Countable J := ((Branches.segment_countable β).mono
    (show J ⊆ Iic β from fun _ h => h.2.1)).to_subtype
  let D (j : J) := {q : P | ∃ L : Ladder j.val, ∃ z, ∀ f : Writer,
      Writes (f ∘ L.seq) z → (T.test j.val f).atCond q}
  have dense (j) : Dense (D j) := T.solve _ j.property.2.2
  obtain ⟨q,k,hit⟩ := together tot D dense p
  have decide (j : J) : q ∈ D j := by
    obtain ⟨r,⟨L,z,f⟩,qr⟩ := hit j
    exact ⟨L,z,fun w h => Value.down _ qr (f w h)⟩
  change ∀ j : J, ∃ L : Ladder j.val, ∃ z, ∀ f : Writer,
    Writes (f ∘ L.seq) z → (T.test j.val f).atCond q at decide
  choose L z b using decide
  obtain ⟨w,e,g⟩ := write_many (J := J) (d := Subtype.val) Subtype.val_injective
    L s.top (fun j => j.property.1) z s.words
  refine ⟨q,k,part β w,⟨l,fun i m => (read_part _ _ (m.trans_le l)).trans (e i m)⟩,
    rfl,(T.valid_at ..).mpr ?_⟩
  intro d m h
  apply T.stable _ h w _ ∅ finite_empty (fun i hi _ => read_part _ _ (hi.trans_le m)) q
  rcases le_or_gt d s.top with v|v
  · exact T.stable _ h _ _ ∅ finite_empty (fun i hi _ => e i (hi.trans_le v)) q
      (Value.down _ k ((T.valid_at ..).mp a d v h))
  let j : J := ⟨d,v,m,h⟩
  exact b j w (g j)

end Task

end
end PaperII.CHSecond
