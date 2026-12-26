import PaperII.CHFirstIntervalStep

/-! # Fusing the consecutive moves at a limit -/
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
variable {e}
open HighPath.Tag
open Neutral.ListStep
variable {D : Input P} {K : Cuts a b c} {e' : Mix.Coding (D.task K).system E}
    {R : Frame e'} {J : Type} [LinearOrder J] {M : J → Set (World e')} {r : P}
    {A : Set c.ToType} {i j : J} {bnd : WithTop J}
namespace Cofinal
variable {f : ℕ → J} (co : Cofinal i bnd f) (tw : Tower R M r)
    (V : R.MarksAt (⋃ n, M (f n)) A)


include co in
theorem slice (k : j ∈ band i bnd) :
    ∃ n, j ∈ band (f n) (f (n+1)) := by
  obtain ⟨n,v,m⟩ := wellFounded_lt.has_min {n | j < f n} (co.high _ k)
  change j < f n at v
  cases n with
  | zero => exact (v.not_ge (co.start.symm ▸ k.1)).elim
  | succ n => exact ⟨n,le_of_not_gt fun l => m n l (Nat.lt_succ_self n),
      WithTop.coe_lt_coe.mpr v⟩

include co tw in
theorem path (v : A.Finite) (s : SameOn R M A i bnd)
    (prev : ∀ d < bnd, Reach R M r d)
    {C : LadderTable} (lc : GoodFour C a b (V.full ()))
    (lm : LadderAt C (otp (V.full ()) ω₁)) (w : Word)
    (u : Fiber e') (k : HighPath.Tag.next u ∈ R.hull (M i) A) (l : r ≤ u.base) :
    ∃ F : ℕ → Step (D.task K),
      (∀ n, r ≤ (F n).base) ∧ (F 0).pack e' ≤ u ∧
      Pile (fun n => (F n).stem) (V.full ()) ∧
      (∀ n j, (F n).stem.top < j → j ≤ (F (n+1)).stem.top →
        ACode.Pass C a b ((F (n+1)).stem.node j) (V.full ()) w) ∧
      ∀ n, R.Hits (M '' band (f n) (f (n+1))) ((F (n+1)).pack e') := by
  obtain ⟨t,b0,h⟩ := co.schedule tw V v
  let X (n : ℕ) := {x : Finset Ix × Step (D.task K) // Positioned V r n x.1 x.2}
  have go (n : ℕ) (x : X n) : ∃ y : X (n+1),
      y.val.2.pack e' ≤ x.val.2.pack e' ∧
      R.Hits (M '' band (f n) (f (n+1))) (y.val.2.pack e') ∧
      Step.New x.val.2.stem y.val.2.stem ↑(t n) ∧
      ∀ j, x.val.2.stem.top < j → j ≤ y.val.2.stem.top →
        ACode.Pass C a b (y.val.2.stem.node j) (V.full ()) w := by
    obtain ⟨z,y,p,d⟩ := co.advance tw V v s prev lc lm w n (t n) (b0 n) x.property
    exact ⟨⟨(z,y),p⟩,d⟩
  choose move ok using go
  obtain ⟨x,a,k',i⟩ := (tw.good i).start v.countable (s i (co.start ▸ co.mem 0)) (tw.met _) k l
  have start : Positioned V r 0 ∅ x := by
    unfold Positioned
    rw [co.start,V.arg_nil]
    exact ⟨a,k'⟩
  let B (n : ℕ) : X n := Nat.rec (motive := X) ⟨(∅,x),start⟩ move n
  let F (n : ℕ) := (B n).val.2
  have dec (n : ℕ) : (F (n+1)).stem ≤ (F n).stem :=
    ((Step.pack_le e').mp (ok n (B n)).1).2
  have mark (n : ℕ) : Step.New (F n).stem (F (n+1)).stem ↑(t n) := (ok n (B n)).2.2.1
  refine ⟨F,fun n => (B n).property.2,i,⟨antitone_nat_of_succ_le dec,fun n => (mark n).1,?_,?_⟩,
    fun n => (ok n (B n)).2.2.2,fun n => (ok n (B n)).2.1⟩
  · intro n z m
    exact mem_iUnion.mpr ⟨(B n).val.1, Eval.mono (R.terms_mono (part M f n)) Subset.rfl
      (contained tw V v (B n).property m)⟩
  intro z m
  obtain ⟨n,d⟩ := h z m
  exact ⟨n+1,(mark n).2 _ (mark n).1 le_rfl d⟩

end Cofinal

end
end PaperII.CHFirst
