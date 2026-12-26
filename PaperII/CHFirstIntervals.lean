import PaperII.CHFirstDesk

/-! # Induction along intervals of a countable tower -/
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

def band (i : J) (bnd : WithTop J) := {j : J | i ≤ j ∧ (j : WithTop J) < bnd}

theorem band_base (v : (i : WithTop J) < bnd) : i ∈ band i bnd := ⟨le_rfl,v⟩

theorem at_end (i j : J) : band i (j : WithTop J) = Ico i j := by
  ext
  simp [band]


theorem upto {X : Type} {M : J → Set X} (m : Monotone M)
    {f : ℕ → J} (h : Monotone f) {l} (v : Uses (⋃ n, M (f n)) l) :
    ∃ n, Uses (M (f n)) l := by
  induction l with
  | nil => exact ⟨0,by simp [Uses]⟩
  | cons x l ih =>
    obtain ⟨k,s⟩ := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
    obtain ⟨j,w⟩ := mem_iUnion.mp (v _ (List.mem_cons_self ..))
    refine ⟨max k j,?_⟩
    intro y b
    rcases List.mem_cons.mp b with rfl|g
    · exact m (h (le_max_right _ _)) w
    exact m (h (le_max_left _ _)) (s _ g)

structure Tower (R : Frame e') (M : J → Set (World e')) (r : P) : Prop where
  good : ∀ j, Desk R (M j)
  mono : Monotone M
  knows : ∀ i j, i ≤ j → R.Knows (M '' band i j) (M j)
  union : ∀ f : ℕ → J, Monotone f → Desk R (⋃ n, M (f n))
  met : ∀ j, Met (M j) r
  total : Total P

def SameOn (R : Frame e') (M : J → Set (World e')) (A : Set c.ToType)
    (i : J) (bnd : WithTop J) :=
  ∀ j ∈ band i bnd, R.Same (M j) A

def Reach (R : Frame e') (M : J → Set (World e')) (r : P) (bnd : WithTop J) :=
  ∀ i : J, (i : WithTop J) < bnd → ∀ A : Set c.ToType, A.Finite → SameOn R M A i bnd →
    ∀ u : Fiber e', HighPath.Tag.next u ∈ R.hull (M i) A → r ≤ u.base →
      R.Possible (M '' band i bnd) r u

structure Cofinal (i : J) (bnd : WithTop J) (f : ℕ → J) : Prop where
  start : f 0 = i
  rise : ∀ n, f n < f (n+1)
  mem : ∀ n, f n ∈ band i bnd
  high : ∀ j ∈ band i bnd, ∃ n, j < f n

theorem cofinal [Countable J] (v : (i : WithTop J) < bnd)
    (h : ¬∃ j ∈ band i bnd, ∀ k ∈ band i bnd, k ≤ j) :
    ∃ f, Cofinal i bnd f := by
  let U := band i bnd
  obtain ⟨g,u⟩ := (Set.to_countable U).exists_eq_range ⟨i,band_base v⟩
  have k (n : ℕ) (x : U) : ∃ y : U, x.val < y.val ∧ g n < y.val := by
    have m : g n ∈ U := u.symm ▸ mem_range_self n
    have a : max x.val (g n) ∈ U := (max_choice x.val (g n)).elim
      (fun b => b.symm ▸ x.property) (fun b => b.symm ▸ m)
    by_contra l
    exact h ⟨_,a,fun y hy => le_of_not_gt fun d =>
      l ⟨⟨y,hy⟩,(max_lt_iff.mp d).1,(max_lt_iff.mp d).2⟩⟩
  choose y hy using k
  let f (n : ℕ) := Nat.rec (motive := fun _ => U) ⟨i,band_base v⟩ y n
  refine ⟨fun n => (f n).val,rfl,fun n => (hy n _).1,fun n => (f n).property,?_⟩
  intro j k
  obtain ⟨n,rfl⟩ := show j ∈ range g from u ▸ k
  exact ⟨n+1,(hy n _).2⟩

namespace Tower
variable (tw : Tower R M r)

theorem segment (v : (j : WithTop J) < bnd) (s : SameOn R M A i bnd) :
    SameOn R M A i j := by
  intro k l
  exact s k ⟨l.1,l.2.trans v⟩

include tw in
theorem final (z : A.Finite) (s : SameOn R M A i bnd)
    (u : Fiber e') (k : HighPath.Tag.next u ∈ R.hull (M i) A) (l : r ≤ u.base)
    (mj : j ∈ band i bnd) (last : ∀ k ∈ band i bnd, k ≤ j)
    (prev : Reach R M r j) : R.Possible (M '' band i bnd) r u := by
  have start : ∃ y ≤ u, HighPath.Tag.next y ∈ R.hull (M j) A ∧ r ≤ y.base ∧
      R.Hits (M '' band i j) y := by
    rcases eq_or_lt_of_le mj.1 with rfl|h
    · exact ⟨u,le_rfl,k,l,by simp [Frame.Hits,at_end]⟩
    have k' := Code.mono R.C (tw.mono h.le) (Subset.refl A) k
    have f := prev i (WithTop.coe_lt_coe.mpr h) A z (segment mj.2 s) u k l
    exact ((tw.knows _ _ h.le).reflect A z.countable).obtain
      ((tw.good j).good.met (s j mj) (tw.met j)) k' f
  obtain ⟨w,g,n,p,b⟩ := start
  obtain ⟨q,t,y,o,e,d⟩ := (tw.good j).singleton tw.total z.countable (s j mj) (tw.met j) n p
  refine ⟨q,t,y,o.trans g,e,?_⟩
  rintro _ ⟨m,c,rfl⟩
  rcases eq_or_lt_of_le (last _ c) with rfl|h
  · exact d _ (mem_singleton _)
  exact b.down o _ ⟨m,⟨c.1,WithTop.coe_lt_coe.mpr h⟩,rfl⟩

end Tower

end
end PaperII.CHFirst
