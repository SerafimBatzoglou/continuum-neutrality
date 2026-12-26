import PaperII.CHSecondLimit

/-! # Simultaneous decisions of the prefix traces and the writing tests -/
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

variable {J : Type} [LinearOrder J] [Countable J] {N : J → ModelOf c} {i j k : J}
  {S : Set J} {x : Node T} {F : Set I} {w : Writer}

def settle (p q : P) : Set P :=
  {r | ¬ Compatible r p ∨ ¬ Compatible r q ∨ r ≤ p ∧ r ≤ q}

theorem settle_dense (p q : P) : Dense (settle p q) := by
  intro r
  by_cases a : Compatible r p
  · obtain ⟨t,l,b⟩ := a
    by_cases k : Compatible t q
    · obtain ⟨s,d,h⟩ := k
      exact ⟨s,d.trans l,.inr (.inr ⟨d.trans b,h⟩)⟩
    exact ⟨t,l,.inr (.inl k)⟩
  exact ⟨r,le_rfl,.inl a⟩

def direct (c : Mix.Coding T.system E) : Rule (Tag c)
  | [.pre p,.pre q] => ⟨{Tag.request (settle p q)},countable_singleton _⟩
  | _ => ⟨∅,countable_empty⟩

def Extendable (M : ModelOf c) (q : P) :=
  ∀ D ∈ M.demands, Dense D → ∃ u ∈ M.bases, u ∈ D ∧ q ≤ u

theorem read (k : Iteration.Skolem.Closed (direct c) M.mem) (e : Extendable M q) :
    ReadyAt M q := by
  refine ⟨fun _ m => m.1,?_,fun _ v _ y b => ⟨y,v.2.trans b⟩,?_⟩
  · rintro x ⟨a,l⟩ y ⟨b,d⟩
    have i : Tag.pre x ∈ M.mem := a
    have j : Tag.pre y ∈ M.mem := b
    obtain ⟨u,m,h,g⟩ := e _ (k [Tag.pre x,Tag.pre y] (by simp [i,j]) (mem_singleton _))
      (settle_dense x y)
    exact ⟨u,⟨m,g⟩,(h.resolve_left (fun f => f ⟨q,g,l⟩)).resolve_left fun f => f ⟨q,g,d⟩⟩
  intro D k b
  obtain ⟨u,m,h,l⟩ := e _ k b
  exact ⟨u,⟨m,l⟩,h⟩

def need (M : ModelOf c) (p : P) (D : Set P) : Set P :=
  {q | ¬ Compatible q p ∨ ∃ u ∈ M.bases, u ∈ D ∧ q ≤ u}

theorem need_dense (h : MasterAt M p) {D : Set P} (m : D ∈ M.demands) (k : Dense D) :
    Dense (need M p D) := by
  intro q
  by_cases a : Compatible q p
  · obtain ⟨r,l,b⟩ := a
    obtain ⟨u,s,i,t,d,g⟩ := h _ m k r b
    exact ⟨t,d.trans l,.inr ⟨u,s,i,g⟩⟩
  exact ⟨q,le_rfl,.inl a⟩

omit [LinearOrder J] in
theorem trace_prefix (tot : Total P) (h : ∀ j, MasterAt (N j) p) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ j, Extendable (N j) r := by
  let B (j : J) := {D ∈ (N j).demands | Dense D}
  have sm (j) : (B j).Countable := ((N j).count.preimage
    (show Function.Injective (Tag.request (c := c)) from fun _ _ => Tag.request.inj)).mono
      fun _ l => l.1
  let (j : J) : Countable (B j) := (sm j).to_subtype
  let D (x : Σ j, B j) := need (N x.1) p x.2
  have k (x) : Dense (D x) := need_dense (h x.1) x.2.property.1 x.2.property.2
  obtain ⟨q,l,d⟩ := together tot D k p
  refine ⟨q,l,?_⟩
  intro r b j E m v
  obtain ⟨s,a,f⟩ := d ⟨j,E,m,v⟩
  obtain ⟨u,o,z,t⟩ := a.resolve_left (fun g => g ⟨q,f,l⟩)
  exact ⟨u,o,z,b.trans (f.trans t)⟩

theorem choose_tests (T : Task P) (tot : Total P) (p : P) (δ : I) :
    ∃ q ≤ p, ∀ d ≤ δ, AtLimit d → Can T d q := by
  let A := {d : I | d ≤ δ ∧ AtLimit d}
  have : Countable A := ((Branches.segment_countable δ).mono
    (show A ⊆ Iic δ from fun _ u => u.1)).to_subtype
  let D (i : A) : Set P := {q | Can T i.val q}
  have d (i : A) : Dense (D i) := T.solve _ i.property.2
  obtain ⟨q,l,f⟩ := together tot D d p
  refine ⟨q,l,?_⟩
  intro i k a
  obtain ⟨r,⟨L,z,b⟩,s⟩ := f ⟨i,k,a⟩
  exact ⟨L,z,fun w m => Value.down _ s (b w m)⟩

variable {L : J → Base P E} (g : Towers.Chain (Good c (direct c)) (requests c (direct c)) L)

omit [Countable J] in
theorem family_image (g : Towers.Chain (Good c (direct c)) (requests c (direct c)) L) (U : Set J) :
    family c (direct c) (L '' U) = (fun j => (g.good j).model) '' U := by
  ext M
  constructor
  · rintro ⟨_,⟨i,k,rfl⟩,_,rfl⟩
    exact ⟨i,k,rfl⟩
  rintro ⟨i,k,rfl⟩
  exact ⟨_,mem_image_of_mem L k,g.good i,rfl⟩

theorem setup (tot : Total P) (h : ∀ j, Towers.generic (inferInstance : Preorder P) (L j) p) :
    ∃ q ≤ p, System (fun j => (g.good j).model) q := by
  obtain ⟨r,d,f⟩ := trace_prefix tot (N := fun j => (g.good j).model)
    (p := p) fun j => (g.good j).master (h j)
  obtain ⟨q,l,b⟩ := choose_tests T tot r (cap (range (fun j => (g.good j).model)))
  refine ⟨q,l.trans d,fun j => read (g.good j).extra (f _ l j),?_,b⟩
  intro i j m
  rw [← family_image g]
  exact g.prior i j j m le_rfl (g.good j)

theorem lifted (k : Good c (direct c) m)
    (a : All k.model p t) : Towers.lifted c.order m (Task.pair c p t) := by
  intro D d b r l
  rw [← k.sets] at d
  obtain ⟨y,s,e,f⟩ := a D ⟨d,fun x => (b x).imp fun _ h => h.symm⟩
  rw [k.names] at s
  exact ⟨y,s,e,r,c.order.le_refl _,c.order.le_trans _ _ _ l f⟩

theorem tower_step [Nonempty P] (tot : Total P) (c : Mix.Coding T.system E) :
    Towers.TowerStep (inferInstance : Preorder P) c.order := by
  refine ⟨Good c (direct c),requests c (direct c),often c _,suitable_requests c _,?_⟩
  intro J _ _ _ _ L g x m p l h
  obtain ⟨q,d,sys⟩ := setup g tot (p := p) h
  have k := sys.ready ⊥
  have xm : x ∈ (g.good ⊥).model.names := by rw [(g.good ⊥).names]; exact m
  have xb : x.1 ∈ insideAt (g.good ⊥).model q :=
    ⟨(g.good ⊥).model.closed [Tag.name x]
      (by simpa using (show Tag.name x ∈ (g.good ⊥).model.mem from xm)) (mem_insert _ _),d.trans l⟩
  obtain ⟨a,⟨u,i⟩,e,b⟩ := ModelOf.initial k xm xb
  have lt : Lives (g.good ⊥).model q a := ⟨i,(g.good ⊥).model.sees ⟨u,e⟩⟩
  obtain ⟨t,v,le,f⟩ := solve tot sys lt
  exact ⟨q,d,Task.pure c t,c.order.le_trans _ _ _ (Task.pair_le c v i le) b,
    fun j => lifted (g.good j) (f j)⟩

end Stages

end
end PaperII.CHSecond
