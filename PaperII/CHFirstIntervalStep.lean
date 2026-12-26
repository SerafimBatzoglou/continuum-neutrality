import PaperII.CHFirstApex

/-! # One move between cofinal levels of a tower -/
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


def Positioned (V : R.MarksAt (⋃ n, M (f n)) A) (r : P) (n : ℕ) (z : Finset Ix)
    (x : Step (D.task K)) :=
  Known (R.hull (M (f n)) (V.args z)) x ∧ r ≤ x.base

include co tw in
theorem stable (s : SameOn R M A i bnd) (z : Finset Ix) :
    SameOn R M (V.args z) i bnd := by
  intro j h
  obtain ⟨n,l⟩ := co.high _ h
  exact Frame.preserve V (tw.good _).good (s j h) ((tw.mono l.le).trans (part M f n)) z

include tw in
theorem contained (v : A.Finite) {n z x} (p : Positioned V r n z x) :
    x.stem.node x.stem.top ⊆ R.pts (M (f n)) (V.args z) := by
  rw [(tw.good _).good.pts]
  exact ((tw.good _).rich _ (V.arg_fin v z).countable).1.1.sub _ p.1

include co tw in
theorem advance (v : A.Finite) (s : SameOn R M A i bnd)
    (prev : ∀ d < bnd, Reach R M r d)
    {C : LadderTable} (lc : GoodFour C a b (V.full ()))
    (lm : LadderAt C (otp (V.full ()) ω₁)) (w : Word)
    (n : ℕ) (t : Finset c.ToType)
    (sub : ↑t ⊆ R.pts (M (f n)) (Frame.domain V)) {z x}
    (p : Positioned V r n z x) :
    ∃ u y, Positioned V r (n+1) u y ∧ y.pack e' ≤ x.pack e' ∧
      R.Hits (M '' band (f n) (f (n+1))) (y.pack e') ∧
      Step.New x.stem y.stem ↑t ∧
      ∀ j, x.stem.top < j → j ≤ y.stem.top →
        ACode.Pass C a b (y.stem.node j) (V.full ()) w := by
  let m := tw.good (f n)
  let k := tw.good (f (n+1))
  obtain ⟨z',zz,t0⟩ := add V n t sub z
  obtain ⟨u,zu,pass⟩ := Frame.stamp V k.good (co.apex tw).good (part M f (n+1))
    (R.mu_bound k.good k.mu A) (co.gap tw V v (n+1)) lc lm z' w
  have cnt := V.arg_fin v u
  have same := co.stable tw V s u
  have hx : Known (R.hull (M (f n)) (V.args u)) x :=
    Code.mono R.C Subset.rfl (V.arg_mono (zz.trans zu)) p.1
  let L := t ∪ u.image V.pt
  have eq : (↑L : Set c.ToType) = ↑t ∪ V.pt '' ↑u := by simp [L]
  have inside : ↑L ⊆ R.m.points (R.hull (M (f n)) (V.args u)) := by
    rw [eq,← m.good.pts]
    refine union_subset (t0.trans (Eval.mono Subset.rfl (V.arg_mono zu))) ?_
    exact fun x h => m.good.basis _ _ (Or.inr h)
  obtain ⟨y,hy,bx,l,d⟩ := (m.rich _ cnt.countable).2.1 x hx L inside
  have hi := (co.mem (n+1)).2
  have g := prev _ hi _ (WithTop.coe_lt_coe.mpr (co.rise n)) _ cnt
    (fun j h => same j ⟨(co.mem n).1.trans h.1,h.2.trans hi⟩)
    (y.pack e') hy (show r ≤ y.base by rw [bx]; exact p.2)
  have b := same _ (co.mem (n+1))
  have a := (co.rise n).le
  obtain ⟨u',o,h,hb,hits⟩ := ((tw.knows _ _ a).reflect _ cnt.countable).obtain
    (k.good.met b (tw.met _)) (Code.mono R.C (tw.mono a) Subset.rfl hy) g
  obtain ⟨y',t',b',l'⟩ := k.start cnt.countable b (tw.met _) h hb
  have pos : Positioned V r (n+1) u y' := ⟨t',b'⟩
  have dec := l'.trans o
  have new := d.extend ((Step.pack_le e').mp dec).2
  rw [eq] at new
  refine ⟨u,y',pos,dec.trans ((Step.pack_le e').mpr ⟨bx.le,l⟩),hits.down l',
    ⟨new.1,fun j i k => subset_union_left.trans (new.2 j i k)⟩,?_⟩
  intro j i k
  exact pass _ ((y'.stem.sub k le_rfl).trans (contained tw V v pos))
    (subset_union_right.trans (new.2 j i k))

end Cofinal

end
end PaperII.CHFirst
