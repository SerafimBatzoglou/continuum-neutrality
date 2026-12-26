import PaperII.HighRandomBest
import PaperII.HighPathField

/-! # A master condition keeping all countably many local choices earlier -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

open HighPath HighPath.NamedGame HighPath.NamedGame.Field
open Moore.Iteration.Skolem (Often)

theorem proper_cut [Countable J] (h : PhiTree.Proper P) (p : P)
    (D : I → J → Set P) (l : ∀ i j x, ∃ y ≤ x, y ∈ D i j) (b : I → J → P → I) :
    ∃ q ≤ p, ∃ δ, AtLimit δ ∧ ∃ C : Set P, C.Countable ∧
      ∀ i < δ, ∀ j, (∀ y ∈ C, b i j y < δ) ∧
        ∀ r ≤ q, ∃ y ∈ C, y ∈ D i j ∧ Compatible r y := by
  let c := Token.conditionCode (P := P) (X := I)
  let d := Token.dense (P := P) (X := I)
  let o := Token.obj (P := P) (X := I)
  have tr := NamedGame.trace o oi Syntax.firstLimit
  have m := proper_hulls (ci (X := I)) di h
  have k : Often fun M : Set (Token P I) => ∀ i, o i ∈ M →
      ∀ j, d (D i j) ∈ M ∧ ∀ y, c y ∈ M → o (b i j y) ∈ M := by
    apply visit oi
    intro i
    apply Often.count
    intro j
    exact (Often.include_one _).and (visit ci fun _ => Often.include_one _)
  have cnt := Often.all (P := fun M : Set (Token P I) => M.Countable) fun _ a => a
  obtain ⟨M,cp,s,⟨δ,_,e,z⟩,f,a⟩ := HighPath.realize
    ((Often.include_one (c p)).and (cnt.and (tr.and (m.and k))))
  obtain ⟨q,g,u⟩ := f p cp
  refine ⟨q,g,δ,Check.limit_iff.mp e,c ⁻¹' M,s.preimage ci,?_⟩
  intro i hi j
  have w : i ∈ o ⁻¹' M := by rw [z];exact hi
  obtain ⟨b,v⟩ := a i w j
  constructor
  · intro y m
    exact show _ ∈ Iio δ from z ▸ (show _ ∈ o ⁻¹' M from v y m)
  exact u _ b (fun x => by obtain ⟨y,l,k⟩ := l i j x;exact ⟨y,k,l⟩)

theorem combine_best {C : Set P} (c : C.Countable) (V : C → Value (Cond P X))
    (h : ∀ y, Prior D α (V y))
    (d : ∀ r ≤ p, ∃ y : C, ∃ s ≤ r, Best t D E N s (V y) ε) :
    ∃ v, Prior D α v ∧ Best t D E N p v ε := by
  obtain ⟨y,_⟩ := d p le_rfl
  have : Countable C := c.to_subtype
  have : Nonempty C := ⟨y⟩
  let R (y : C) (q : P) := Incompatible q p ∨ Best t D E N q (V y) ε
  have den (x) : ∃ q ≤ x, ∃ z, R z q := by
    by_cases i : Compatible x p
    · obtain ⟨q,l,g⟩ := i
      obtain ⟨z,r,b,o⟩ := d q g
      exact ⟨r,b.trans l,z,.inr o⟩
    exact ⟨x,le_rfl,y,.inl i⟩
  have down (z : C) (q x : P) (l : q ≤ x) : R z x → R z q := by
    rintro (i|i)
    · exact Or.inl fun ⟨r,v,h⟩ => i ⟨r,v.trans l,h⟩
    exact Or.inr fun w a => (i w a).filter_mono (generic_mono l)
  obtain ⟨n,k⟩ := select_local den down
  let F z := BooleanTest.pull (Cond.proj (X := X)) (n.val z) ⊓ V z
  refine ⟨⨆ z, F z,Prior.some (fun z => (Prior.param _).inf (h z)),?_⟩
  intro w o
  apply local_generic
  intro r l
  obtain ⟨s,a,z,m,b⟩ := k r
  refine ⟨s,a,?_⟩
  have e := Depicts.some t (fun j => (depicts_pull (n.val j)).inf (depicts t (V j)))
  have u (j : C) : ∀ᶠ G in generic s, seen (n.val j) G ↔ j = z := by
    by_cases i : j = z
    · subst j
      exact (seen_at m).mono fun _ x => iff_of_true x rfl
    have no : (n.val j)ᶜ.atCond s := fun x v q => i (n.single x j z q (Value.down _ v m))
    exact (unseen_at no).mono fun _ x => iff_of_false x i
  filter_upwards [(depicts t _).eq t e s,eventually_countable_forall.mpr u,
    b.resolve_left (fun j => j ⟨s,le_rfl,a.trans l⟩) w o] with G eq q g
  rw [eq]
  have e : (⨆ j, (if seen (n.val j) G then ⊤ else ⊥) ⊓ val t (V j) G) = val t (V z) G := by
    apply le_antisymm
    · refine iSup_le fun j => ?_
      by_cases i : j = z <;> simp [q,i]
    exact le_iSup_of_le z (by simp [q])
  rwa [e]

theorem best_cut [Countable J] (prop : PhiTree.Proper P) (p : P)
    (D : Data (Cond P X)) (W : I → J → Value (Cond P X)) :
    ∃ q ≤ p, ∃ δ, AtLimit δ ∧ ∀ i < δ, ∀ j N,
      ∃ v, Prior D (Iio δ) v ∧ Best t D (W i j) N q v 0 := by
  let A (i : I) (x : J × ℕ × ℕ) := {r | ∃ v, Prior D univ v ∧
    Best t D (W i x.1) x.2.1 r v (cost x.2.2)}
  have d (i x r) : ∃ y ≤ r, y ∈ A i x := near_best t D _ _ _ _
  have s (i x r) : ∃ v b, (∀ δ > b, Prior D (Iio δ) v) ∧
      (r ∈ A i x → Best t D (W i x.1) x.2.1 r v (cost x.2.2)) := by
    by_cases k : r ∈ A i x
    · obtain ⟨v,o,a⟩ := k
      obtain ⟨b,h⟩ := o.support
      exact ⟨v,b,h,fun _ => a⟩
    exact ⟨⊥,Syntax.firstLimit,fun _ _ => Prior.bot,fun z => (k z).elim⟩
  choose V b e y using s
  obtain ⟨q,l,δ,u,C,c,g⟩ := proper_cut prop p A d b
  refine ⟨q,l,δ,u,?_⟩
  intro i hi j N
  have near (k : ℕ) : ∃ v, Prior D (Iio δ) v ∧ Best t D (W i j) N q v (cost k) := by
    obtain ⟨cl,cover⟩ := g i hi (j,N,k)
    apply combine_best t c (fun z => V i (j,N,k) z.val)
      (fun z => e i (j,N,k) z.val δ (cl _ z.property))
    intro r a
    obtain ⟨v,m,o,w,h,p⟩ := cover r a
    exact ⟨⟨v,m⟩,w,h,fun b r => (y i (j,N,k) v o b r).filter_mono (generic_mono p)⟩
  choose S b l using near
  exact ⟨_,Prior.lasting b,attained t b l⟩

end
end PaperII.HighRandom
