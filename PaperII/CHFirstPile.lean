import PaperII.CHFirstRun

/-! # Completing the countable sequence of growing ground stems -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

open Neutral.Compact

structure Pile (f : ℕ → Stem a b c) (Y : Set c.ToType) : Prop where
  decr : Antitone f
  rise : ∀ n, (f n).top < (f (n+1)).top
  sub : ∀ n, (f n).node (f n).top ⊆ Y
  cover : ∀ x ∈ Y, ∃ n, x ∈ (f n).node (f n).top

theorem Run.pile {S : Set (World e)} {G : Set P} {ι : Type} {D : ι → LadderTable}
    {u : Fiber e} {target : Word} {F : ℕ → Step T} (M : Model m S)
    (R : Run m S G u D target F) :
    Pile (fun n => (F n).stem) (m.points S) :=
  ⟨R.extends_stem,R.rise,fun n => M.sub _ (R.known n),R.cover⟩

structure Cap (f : ℕ → Stem a b c) (Y : Set c.ToType) (w : Word) (s : Stem a b c) : Prop where
  extends_all : ∀ n, s ≤ f n
  top : ∀ n, (f n).top < s.top
  cof : ∀ i < s.top, ∃ n, i < (f n).top
  node : s.node s.top = Y
  word : (s.rows s.top).word = w

namespace Pile
variable {Y : Set c.ToType} {f : ℕ → Stem a b c} (A : Pile f Y)
include A

theorem series : Y = ⋃ n, (f n).node (f n).top :=
  Subset.antisymm (fun x m => mem_iUnion.mpr (A.cover x m)) (iUnion_subset A.sub)

theorem grow (n : ℕ) :
    Ahead a b ((f n).node (f n).top) ((f (n+1)).node (f (n+1)).top) := by
  have k := A.decr (Nat.le_succ n)
  unfold Stem.node
  rw [← k.2 _ le_rfl]
  exact (f (n+1)).strict _ le_rfl _ (A.rise n)

theorem shape (K : Cuts a b c) : Node a b Y := by
  have h (n) : Node a b ((f n).node (f n).top) := (f n).good _ le_rfl
  have sm : Y.Countable := by rw [A.series]; exact countable_iUnion fun n => (h n).small
  have ini : InitialMu Y := by
    apply initial_of_down K.mu.le sm
    intro i j hi hji
    obtain ⟨n,hn⟩ := A.cover _ hi
    have hh := (h n).initial
    refine A.sub n ((hh.2 _ ((up_val K.mu.le j).trans_lt j.toOrd.property)).mpr ?_)
    exact (show (up K.mu.le j).toOrd.val < (up K.mu.le i).toOrd.val from
      ToType.mk.symm.strictMono (up_mono K.mu.le hji)).trans
      ((hh.2 _ ((up_val K.mu.le i).trans_lt i.toOrd.property)).mp hn)
  have mem {p} (m : HasPoint ((f 0).node (f 0).top) p) : HasPoint Y p := by
    obtain ⟨x,a,e⟩ := m
    exact ⟨x,A.sub _ a,e⟩
  refine ⟨⟨sm,ini⟩,mem (h 0).mu,mem (h 0).first,mem (h 0).second,?_,?_,?_,?_⟩ <;>
    rw [A.series]
  · exact open_limit fun n => bound_mu K (h n).toShape (h (n+1)).toShape (A.grow n)
  · exact open_limit fun n => (A.grow n).first
  · exact open_limit fun n => (A.grow n).second
  exact open_limit fun n => (A.grow n).third

theorem cap (K : Cuts a b c) (w : Word) : ∃ s, Cap f Y w s := by
  obtain ⟨δ,_,hi,cof⟩ := limit_of_increasing (fun n => (f n).top) A.rise
  obtain ⟨r,y,g⟩ := (A.shape K).row w
  let R (i : I) := if h : i < δ then (f (cof _ h).choose).rows i else r
  have last : R δ = r := dite_eq_right (lt_irrefl δ)
  have old (n : ℕ) (i : I) (l : i ≤ (f n).top) : R i = (f n).rows i := by
    have h := l.trans_lt (hi n)
    unfold R
    rw [dite_eq_left h]
    rcases le_total n (cof _ h).choose with b|b
    · exact (A.decr b).2 i l
    exact ((A.decr b).2 i (cof _ h).choose_spec.le).symm
  have s : (R δ).node = Y := by rw [last,y]
  refine ⟨⟨δ,R,?_,?_,?_⟩,fun n => ⟨(hi n).le,old n⟩,hi,cof,s,
    show (R δ).word = w from by rw [last,g]⟩
  · intro i l
    rcases eq_or_lt_of_le l with rfl|h
    · exact s.symm ▸ A.shape K
    obtain ⟨n,k⟩ := cof _ h
    rw [old _ _ k.le]
    exact (f n).good _ k.le
  · intro j e i k
    obtain ⟨n,b⟩ := cof _ (k.trans_le e)
    rcases eq_or_lt_of_le e with rfl|l
    · rw [s,old _ _ b.le]
      exact ((f n).strict _ le_rfl _ b).widen (A.sub _)
    obtain ⟨j',g⟩ := cof _ l
    rw [old _ _ g.le,old _ _ (k.trans g).le]
    exact (f j').strict _ g.le _ k
  intro j e l x hx
  rcases eq_or_lt_of_le e with rfl|h
  · rw [s] at hx
    obtain ⟨n,b⟩ := A.cover _ hx
    exact ⟨_,hi n,by rw [old _ _ le_rfl]; exact b⟩
  obtain ⟨n,k⟩ := cof _ h
  rw [old _ _ k.le] at hx
  obtain ⟨i,b,v⟩ := (f n).cont j k.le l x hx
  exact ⟨i,b,by rw [old _ _ (b.trans k).le]; exact v⟩

end Pile

end
end PaperII.CHFirst
