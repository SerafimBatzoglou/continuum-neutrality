import PaperII.CHSecondHull

/-! # Local tower solutions and the finite requests reflected into later hulls -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

open Moore.Iteration.Skolem (Often Rule Outputs)
namespace Stages
open HighPath.Tag (past before next after)

variable {c : Mix.Coding T.system E} {M : ModelOf c} {m n : Base P E}

abbrev Family (c : Mix.Coding T.system E) := Set (ModelOf c)
variable {A B : Family c} {x : Node T} {F : Set I} {w : Writer}

theorem exists_cap (A : Family c) (sm : A.Countable) :
    ∃ δ : I, IsLUB (ModelOf.height '' A) δ := by
  obtain ⟨β,b⟩ := Reading.bound (sm.image ModelOf.height)
  have z : (upperBounds (ModelOf.height '' A)).Nonempty := ⟨β,fun i m => (b _ m).le⟩
  obtain ⟨δ,u,l⟩ := wellFounded_lt.has_min _ z
  exact ⟨δ,u,fun i m => le_of_not_gt (l i m)⟩

def cap (A : Family c) := if k : A.Countable then (exists_cap A k).choose else Check.index 0

theorem cap_lub (sm : A.Countable) : IsLUB (ModelOf.height '' A) (cap A) := by
  rw [cap,dite_eq_left sm];exact (exists_cap A sm).choose_spec

theorem cap_le (sm : A.Countable) (b : ∀ M ∈ A, M.height ≤ δ) : cap A ≤ δ :=
  (cap_lub sm).2 fun _ h => by obtain ⟨_,i,rfl⟩ := h;exact b _ i

theorem le_cap (sm : A.Countable) (a : M ∈ A) : M.height ≤ cap A :=
  (cap_lub sm).1 (mem_image_of_mem _ a)

theorem cap_above (sm : A.Countable) {i : I} (l : i < cap A) :
    ∃ M ∈ A, i < M.height := by
  by_contra! h
  exact l.not_ge (cap_le sm h)

theorem cap_limit (sm : A.Countable) (b : A.Nonempty) : AtLimit (cap A) := by
  obtain ⟨M,m⟩ := b
  obtain ⟨i,l⟩ := (Check.limit_iff.mpr M.limit).1
  refine Check.limit_iff.mp ⟨⟨i,l.trans_le (le_cap sm m)⟩,?_⟩
  intro i k
  obtain ⟨N,v,d⟩ := cap_above sm k
  obtain ⟨j,w,z⟩ := (Check.limit_iff.mpr N.limit).2 i d
  exact ⟨j,w,z.trans_le (le_cap sm v)⟩

def Lives (M : ModelOf c) (p : P) (x : Node T) :=
  p ≤ x.base ∧ Tag.pair x ∈ M.mem

def All (M : ModelOf c) (p : P) (t : Part) :=
  ∀ D ∈ M.asks, ∃ y ∈ M.names, y ∈ D ∧ c.order.le (Task.pair c p t) y

theorem All.below (h : All M p s) (l : q ≤ p) (d : t ≤ s) (k : (T.valid t).atCond q) :
    All M q t := by
  intro D m
  obtain ⟨y,a,b,g⟩ := h D m
  exact ⟨y,a,b,c.order.le_trans _ _ _ (Task.pair_le c k l d) g⟩

structure Work (A : Family c) (x : Node T) (F : Set I) (w : Writer) (p : P) (t : Part) : Prop where
  start : p ≤ x.base
  valid : (T.valid t).atCond p
  extends' : t ≤ x.data
  length : t.top = cap A
  honors : Honors F w t
  all : ∀ M ∈ A, All M p t

theorem Work.refine (g : Work A x F w p t) (l : q ≤ p) : Work A x F w q t :=
  ⟨l.trans g.start,Value.down _ l g.valid,g.extends',g.length,g.honors,
    fun M m => (g.all M m).below l le_rfl (Value.down _ l g.valid)⟩

def dom (u : Pattern) := Prod.fst '' (u : Set (I × Piece))

def Asked (A : Family c) (x : Node T) (u : Pattern) (p : P) :=
  ∃ t, Work A x (dom u) (letter u) p t

def search (A : Family c) (x : Node T) (u : Pattern) : Set P :=
  {p | (∀ q ≤ p, ¬ Asked A x u q) ∨ Asked A x u p}

theorem search_dense (A : Family c) (x : Node T) (u : Pattern) : Dense (search A x u) := by
  intro p
  by_cases g : ∃ q ≤ p, Asked A x u q
  · obtain ⟨q,l,m⟩ := g
    exact ⟨q,l,.inr m⟩
  push Not at g
  exact ⟨p,le_rfl,.inl g⟩

def Chosen (A : Family c) (x : Node T) (u : Pattern) (p : P) (y : Node T) :=
  y.base = p ∧ Work A x (dom u) (letter u) p y.data

def Reflect (A : Family c) (x : Node T) (u : Pattern) (M : ModelOf c) :=
  search A x u ∈ M.demands ∧ ∀ p ∈ M.bases, Asked A x u p →
    ∃ y, Tag.pair y ∈ M.mem ∧ Chosen A x u p y

def partsOf (A : Family c) := ⋃ N ∈ A, Tag.pair ⁻¹' N.mem

def Rich (A : Family c) (M : ModelOf c) :=
  cap A < M.height ∧ ∀ x ∈ partsOf A, ∀ u ∈ smallPatterns (cap A), Reflect A x u M

def requests (c : Mix.Coding T.system E) (add : Rule (Tag c)) (a : Set (Base P E)) (m : Base P E) :=
  ∀ h : Good c add m, Rich (family c add a) h.model

variable [Nonempty P] (c) (add : Rule (Tag c))

theorem often_reflect (A : Family c) (x : Node T) (u : Pattern) :
    Often fun m => ∀ h : Good c add m, Reflect A x u h.model := by
  have a := often_mem c add (Tag.request (search A x u))
  have i : Function.Injective (HighPath.Tag.past (P := P) (Q := P × Option E)) :=
    fun _ _ => HighPath.Tag.past.inj
  have b (p : P) : Often fun m => ∀ h : Good c add m, Asked A x u p →
      ∃ y, Tag.pair y ∈ h.model.mem ∧ Chosen A x u p y := by
    by_cases g : Asked A x u p
    · obtain ⟨t,k⟩ := g
      let y : Node T := ⟨p,t,k.valid⟩
      exact (often_mem c add (Tag.pair y)).mono fun _ z h _ => ⟨y,z h,rfl,k⟩
    exact Often.all fun _ _ _ j => (g j).elim
  refine (a.and (HighPath.visit i b)).mono fun _ z h => ⟨z.1 h,?_⟩
  intro p k
  rw [h.bases] at k
  exact z.2 p k h

theorem often_rich (A : Family c) (sm : A.Countable) :
    Often fun m => ∀ h : Good c add m, Rich A h.model := by
  have k : (partsOf A).Countable := sm.biUnion fun N _ =>
    N.count.preimage (show Function.Injective (Tag.pair (c := c)) from fun _ _ => Tag.pair.inj)
  have := k.to_subtype
  have := (count_patterns (cap A)).to_subtype
  have b := Often.count (fun x : partsOf A => Often.count (fun u : smallPatterns (cap A) =>
    often_reflect c add A x u))
  exact ((often_high c add (cap A)).and b).mono fun _ v h =>
    ⟨v.1 h,fun x m u l => v.2 ⟨x,m⟩ ⟨u,l⟩ h⟩

theorem suitable_requests : Towers.Suitable (requests c add) :=
  fun a sm => often_rich c add _ (family_count a sm)

omit [Nonempty P] in
def insideAt {c : Mix.Coding T.system E} (M : ModelOf c) (p : P) := {q ∈ M.bases | p ≤ q}

def ReadyAt {c : Mix.Coding T.system E} (M : ModelOf c) (p : P) :=
  Generic M.inside (insideAt M p)

omit [Nonempty P] in
theorem internal {c : Mix.Coding T.system E} {A : Family c} {M : ModelOf c}
    (m : Rich A M) (k : ReadyAt M p)
    (a : x ∈ partsOf A) (fin : (F ∩ Iio (cap A)).Finite)
    (g : Work A x F w p t) :
    ∃ y, Lives M p y ∧ Work A x F w p y.data := by
  obtain ⟨u,e,b⟩ := graph _ fin w
  have sm : u ∈ smallPatterns (cap A) := by
    intro i d
    have l : i.1 ∈ F ∩ Iio (cap A) := e ▸ mem_image_of_mem Prod.fst (show i ∈ (u : Set (I × Piece)) from d)
    exact l.2
  have z : Asked A x u p := by
    refine ⟨t,{g with honors := ?_}⟩
    intro i h l
    have j : i ∈ F ∩ Iio (cap A) := e ▸ (show i ∈ Prod.fst '' (u : Set (I × Piece)) from h)
    exact (g.honors i j.1 l).trans (b i j).symm
  obtain ⟨q,⟨v,l⟩,d⟩ := k.hits _ (m.2 _ a _ sm).1 (search_dense A x u)
  obtain ⟨y,my,eq,r⟩ := (m.2 _ a _ sm).2 _ v (d.resolve_left fun f => f p l z)
  have r' := r.refine l
  refine ⟨y,⟨l.trans_eq eq.symm,my⟩,{r' with honors := ?_}⟩
  intro i h j
  have f : i ∈ F ∩ Iio (cap A) := ⟨h,j.trans_eq r'.length⟩
  exact (r'.honors i (show i ∈ Prod.fst '' (u : Set (I × Piece)) from e.symm ▸ f) j).trans (b i f)

end Stages

end
end PaperII.CHSecond
