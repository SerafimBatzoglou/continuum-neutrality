import PaperII.CHFirstFrame

/-! # The limit model and its finite-marker submodels -/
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

namespace Frame
variable (R : Frame e) {M N : Set (World e)} {A : Set c.ToType}

abbrev MarksAt (M : Set (World e)) (A : Set c.ToType) :=
  Markers R.S (R.terms M) ∅ A

theorem form (m : M.Countable) (e : A.Countable) : Nonempty (R.MarksAt M A) :=
  markers R.S (R.terms_small m) countable_empty e

variable {R} (V : R.MarksAt N A)

def domain (V : R.MarksAt N A) := A ∪ range V.pt

theorem finite_args {l} (h : Uses (domain V) l) :
    ∃ z : Finset Ix, Uses (V.args z) l := by
  induction l with
  | nil => exact ⟨∅,by simp [Uses]⟩
  | cons x l ih =>
    obtain ⟨z,k⟩ := ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    have add (t) (s : z ≤ t) (w : x ∈ V.args t) : Uses (V.args t) (x :: l) := by
      intro y b
      exact (List.mem_cons.mp b).elim (fun e => e.symm ▸ w) (k.mono (V.arg_mono s) _)
    rcases h _ (List.mem_cons_self ..) with b|⟨i,rfl⟩
    · exact ⟨z,add _ le_rfl (.inl b)⟩
    exact ⟨insert i z,add _ (Finset.subset_insert ..)
      (.inr ⟨i,Finset.mem_insert_self ..,rfl⟩)⟩

theorem all (V : R.MarksAt N A) : V.full () = R.pts N (domain V) := by
  apply Subset.antisymm
  · apply iUnion_subset
    exact fun _ => Eval.mono Subset.rfl (union_subset_union_right _ (image_subset_range _ _))
  rintro x ⟨f,k,l,h,w⟩
  obtain ⟨z,s⟩ := finite_args V h
  exact mem_iUnion.mpr ⟨z,f,k,l,s,w⟩

theorem preserve (g : R.Good M) (s : R.Same M A) (t : M ⊆ N) (z : Finset Ix) :
    R.Same M (V.args z) := by
  induction z using Finset.induction_on_max with
  | empty => rwa [V.arg_nil]
  | insert x z h k =>
    have m := (V.last h).mono (R.terms_mono t) Subset.rfl Subset.rfl
    obtain ⟨v,n,w⟩ := g.beta (V.args z)
    have l : v.toOrd.val < coord a b c (lane x) := by
      rw [w]
      unfold coord
      split_ifs
      · exact R.low
      · exact R.low.trans R.S.cuts.ab
      exact R.low.trans_le R.S.cuts.a_le
    have r := m.above () v ⟨n,l⟩
    intro y u b
    have vv : y < V.pt x := (ToType.mk.symm.lt_iff_lt.mp (b.trans_eq w.symm)).trans r
    rw [V.arg_insert] at u
    exact k y (m.endExtension g.closed _ y u vv) b

theorem stamp (g : R.Good M) (k : R.Good N) (s : M ⊆ N)
    (h : HasPoint (R.pts M A) ω₁)
    (gap : otp (R.pts M A) ω₁ < otp (V.full ()) ω₁)
    {C : LadderTable} (lc : GoodFour C a b (V.full ()))
    (lm : LadderAt C (otp (V.full ()) ω₁)) (z : Finset Ix) (w : Word) :
    ∃ u ≥ z, ∀ X ⊆ R.pts M (V.args u), V.pt '' (↑u : Set Ix) ⊆ X →
      ACode.Pass C a b X (V.full ()) w := by
  obtain ⟨U,e⟩ := V.sub (R.terms_mono s) Subset.rfl Subset.rfl
  obtain ⟨n,v⟩ := lm.2.2 _ gap
  obtain ⟨u,p,f⟩ := U.stamp V g.closed g.basis k.closed k.basis (R.terms_mono s) e lc z n w
  refine ⟨u,p,?_⟩
  intro X sub inc
  have same : U.args u = V.args u := by rw [Markers.args,Markers.args,e]
  have l : X ⊆ U.lower u () := by rw [Markers.lower,same]; exact sub
  have a : otp X ω₁ ≤ otp (R.pts M A) ω₁ :=
    type_mono (show proj X ω₁ ⊆ proj (R.pts M A) ω₁ from fun _ y =>
      U.mu g.closed () h u ⟨l y.1,y.2⟩)
  apply f X l (by rwa [e])
  exact le_of_not_gt fun t => ((lt_height_iff lm.1.monotone
    (lm.2.2 _ (a.trans_lt gap)) n).mp t).not_ge (a.trans v)

variable (R)

def muPoint : c.ToType := ToType.mk ⟨ω₁,R.S.cuts.mu⟩

theorem mu_bound (m : R.Good M) (u : R.m R.muPoint ∈ M) (A) :
    HasPoint (R.pts M A) ω₁ := by
  rw [m.pts]
  exact ⟨_,m.sub A u,by simp [muPoint,ToType.toOrd]⟩

def higher (M : Set (World e)) : Reader c.ToType (World e) :=
  fun l => R.m (up R.S.cuts.mu.le (ACode.cut (R.pts M {x | x ∈ l})))

theorem greater {R : Frame e} (n : R.Good N) (u : R.C (R.higher M) ∈ N)
    (v : A.Finite) (b : (R.pts M A).Countable) (i : InitialMu (R.pts N A)) :
    otp (R.pts M A) ω₁ < otp (R.pts N A) ω₁ := by
  let x := ACode.cut (R.pts M A)
  have h : up R.S.cuts.mu.le x ∈ R.pts N A := by
    rw [n.pts]
    refine ⟨R.higher M,u,v.toFinset.toList,fun _ l => by simpa using l,?_⟩
    simp [higher,x]
  have k := (i.2 _ ((up_val _ _).trans_lt x.toOrd.property)).mp h
  rw [up_val,show x.toOrd.val = otp (R.pts M A) ω₁ from
    Check.index_val (Check.otp_countable b _)] at k
  exact k

end Frame

end
end PaperII.CHFirst
