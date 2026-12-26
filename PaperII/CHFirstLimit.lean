import PaperII.CHFirstIntervalPath

/-! # The terminal node at an interval without a last member -/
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

namespace Tower
variable (tw : Tower R M r)
include tw

theorem limit {f : ℕ → J} (co : Cofinal i bnd f) (v : A.Finite) (s : SameOn R M A i bnd)
    (prev : ∀ d < bnd, Reach R M r d)
    (u : Fiber e') (k : HighPath.Tag.next u ∈ R.hull (M i) A) (l : r ≤ u.base) :
    R.Possible (M '' band i bnd) r u := by
  have m := co.apex tw
  obtain ⟨V⟩ := R.form m.count v.countable
  have sm : (Frame.domain V).Countable := v.countable.union (countable_range _)
  have y := m.countPts sm
  have d := m.well sm
  rw [← Frame.all] at y d
  obtain ⟨p,tr,z⟩ := Quad.dense a b _ D tw.total y d r
  let C := Quad.decode a b (V.full ()) (Quad.read a b (V.full ()) D p)
  have lock : D.Locked p a b (V.full ()) C := Quad.read_lock a b _ D z
  have lc : GoodFour C a b (V.full ()) := by
    intro i
    unfold coord
    split_ifs
    · exact lock.2.1.1
    · exact lock.2.2.1.1
    exact lock.2.2.2.1
  obtain ⟨q,t,g,key⟩ := D.decide_key tw.total p (ACode.cut (V.full ()))
  obtain ⟨w,code⟩ := code_exists g (ACode.cut (V.full ()))
  obtain ⟨F,base,start,pile,pass,hits⟩ := co.path tw V v s prev lc lock.1.1 w u k l
  obtain ⟨stem,o⟩ := pile.cap K w
  have ok : ((D.task K).active (some stem)).atCond q := by
    apply o.active (fun n => Value.down _ ((t.trans tr).trans (base n)) (F n).ok)
    intro p' j
    exact ⟨p',le_rfl,C,g,lock.down (j.trans t),key.down j,code,o.passes pile ⟨0,fun n _ => pass n⟩⟩
  let fin : Step (D.task K) := ⟨q,stem,ok⟩
  have down (n) : fin.pack e' ≤ (F n).pack e' :=
    (Step.pack_le e').mpr ⟨(t.trans tr).trans (base n),o.extends_all n⟩
  refine ⟨q,t.trans tr,fin.pack e',(down 0).trans start,rfl,?_⟩
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨n,a⟩ := co.slice h
  exact (hits n).down (down _) _ ⟨x,a,rfl⟩

theorem reach [Countable J] [WellFoundedLT J] (bnd : WithTop J) : Reach R M r bnd := by
  induction bnd using WellFoundedLT.induction with
  | ind bnd prev =>
    intro i v A z s u k l
    by_cases h : ∃ j ∈ band i bnd, ∀ k ∈ band i bnd, k ≤ j
    · obtain ⟨j,m,t⟩ := h
      exact tw.final z s u k l m t (prev _ m.2)
    obtain ⟨f,co⟩ := cofinal v h
    exact tw.limit co z s prev u k l
end Tower

end
end PaperII.CHFirst
