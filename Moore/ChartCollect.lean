import Moore.Aggregate

/-!
Ground closures of a fixed chart. For any fixed finite support and
finite decoration set, all relevant test-free queries fit in a
countable set. This includes every finite pattern below the last node.
-/
namespace Moore.Iteration.Chart
open Traces Set Ordinal Reading Successor Skolem Skolem.Tag
open Successor.Stage (FiniteParts parts_count bare_count Bare)
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
  {X Z J U : Type} [PartialOrder X] [OrderBot X] [Preorder U]
  {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
  {H : Skeleton A L B} {D : O → Signals A L} {i : O}
  {R : Presentation (H.language D) i} {E : DenseFamily A L U}
  (V : Chart (H.language D) i P) (M : V.Picks R E)
  (G : Geometry (H.language D)) (cov : Relative.Cover (Cond _ R))
  (nil : P.body ⊥ = ∅) (N : Finset X) (B₀ : Finset Z)

include G in
theorem name_inj {x y : X} (nx : x ≠ ⊥) (ny : y ≠ ⊥)
    (e : (H.language D).name (V.node x) = (H.language D).name (V.node y)) :
    x = y := by
  have k : (⟨V.node x,(V.legal x nx).1⟩ : Skolem.Small A) =
      ⟨V.node y,(V.legal y ny).1⟩ := G.coding e
  exact V.injective _ _ nx ny (congrArg Subtype.val k)

include G V in
theorem pred_count (x : X) : (Iio x).Countable := by
  by_cases nx : x = ⊥
  · simp [nx]
  let S := {y | y ≠ ⊥ ∧ y < x}
  have maps : MapsTo (fun y => (H.language D).name (V.node y)) S (V.node x) :=
    fun y h => ((V.below y x h.1 nx).mp h.2).2.1
  have small := maps.countable_of_injOn (fun _ m _ n => V.name_inj G m.1 n.1)
    (V.legal _ nx).1
  apply ((countable_singleton (⊥ : X)).union small).mono
  intro y h
  exact or_iff_not_imp_left.mpr fun ne => ⟨ne,h⟩

def queries (N : Finset X) (s : Set Z) : Set (Query X Z J) :=
  {j | j.last ∈ N ∧ (j.pat : Set X) ⊆ Iio j.last ∧ Bare N s j.bare}

include G V in
theorem queries_count {s : Set Z} (hs : s.Countable) :
    (queries (J := J) N s).Countable := by
  let shape (x : X) := (fun d : Stage.Step X Z J × Finset X => Query.mk d.1 x d.2) ''
    ({r : Stage.Step X Z J | Bare N s r} ×ˢ FiniteParts (Iio x))
  have cs (x) : (shape x).Countable :=
    ((bare_count N hs).prod (parts_count (V.pred_count G x))).image _
  apply (N.countable_toSet.biUnion (fun x _ => cs x)).mono
  rintro ⟨u,x,f⟩ ⟨m,h,k⟩
  exact mem_iUnion₂.mpr ⟨x,m,(u,f),⟨k,h⟩,rfl⟩

def region (P : Stage X Z J a b hc K) (x : Answer A L X Z J U) : Set c.ToType :=
  ⋃ y ∈ (x.localStep.nodes : Set X), P.node y

omit [Preorder U] in
include nil in
theorem region_count (x : Answer A L X Z J U) : (region P x).Countable := by
  apply x.localStep.nodes.countable_toSet.biUnion
  intro y _
  by_cases ne : y = ⊥
  · subst y
    exact (show P.node ⊥ = ∅ from by ext; simp [P.proj,nil]) ▸ countable_empty
  exact P.count y ne

def collect (t : Finset c.ToType) : Sparse R c.ToType :=
  Sparse.aggregate cov M.all (queries N ((B₀ : Set Z) ∪ P.stamp '' (t : Set c.ToType)))
    (V.queries_count G N (B₀.countable_toSet.union (t.countable_toSet.image _)))
    (region P) (region_count nil)

theorem collect_mem {t : Finset c.ToType} {j : Query X Z J}
    (hl : j.last ∈ N) (hp : (j.pat : Set X) ⊆ Iio j.last)
    (hr : Bare N ((B₀ : Set Z) ∪ P.stamp '' (t : Set c.ToType)) j.bare)
    {p : Cond _ R} {x : Answer A L X Z J U} (m : x ∈ (M.all j).output p)
    (y) (hy : y ∈ x.localStep.nodes) :
    P.node y ⊆ (V.collect M G cov nil N B₀ t).output p := by
  intro z hz
  exact mem_iUnion₂.mpr ⟨j,⟨hl,hp,hr⟩,mem_iUnion₂.mpr
    ⟨x,m,mem_iUnion₂.mpr ⟨y,hy,hz⟩⟩⟩

def report (x : Answer A L X Z J U) : Set (Tag A L U) :=
  {plan x.recd, factor x.aux} ∪
    (⋃ y ∈ (x.localStep.nodes : Set X),
      insert (raw ((H.language D).name (V.node y)))
        ((fun z => raw (V.item z)) '' (x.localStep.dec y : Set Z)))

omit [Preorder U] in
theorem report_count (x : Answer A L X Z J U) : (V.report x).Countable :=
  ((countable_singleton _).insert _).union (x.localStep.nodes.countable_toSet.biUnion
    fun y _ => ((x.localStep.dec y).countable_toSet.image _).insert _)

def reports : Sparse R (Tag A L U) :=
  Sparse.aggregate cov M.all (queries N (B₀ : Set Z))
    (V.queries_count G N B₀.countable_toSet) V.report V.report_count

theorem reports_mem {j : Query X Z J} (hl : j.last ∈ N) (hp : (j.pat : Set X) ⊆ Iio j.last)
    (hr : Bare N (B₀ : Set Z) j.bare) {p : Cond _ R} {x : Answer A L X Z J U}
    (m : x ∈ (M.all j).output p) :
    V.report x ⊆ (V.reports M G cov N B₀).output p :=
  fun _ h => mem_iUnion₂.mpr ⟨j,⟨hl,hp,hr⟩,mem_iUnion₂.mpr ⟨x,m,h⟩⟩

omit [Preorder U] in
theorem report_tags {S : Set (Tag A L U)} {x : Answer A L X Z J U} (m : V.report x ⊆ S) :
    plan x.recd ∈ S ∧ factor x.aux ∈ S ∧
    ∀ y ∈ x.localStep.nodes, raw ((H.language D).name (V.node y)) ∈ S ∧
      ∀ z ∈ x.localStep.dec y, raw (V.item z) ∈ S :=
  ⟨m (Or.inl (Or.inl rfl)),m (Or.inl (Or.inr rfl)),fun y hy =>
    ⟨m (Or.inr (mem_iUnion₂.mpr ⟨y,hy,Or.inl rfl⟩)),
      fun z hz => m (Or.inr (mem_iUnion₂.mpr ⟨y,hy,Or.inr ⟨z,hz,rfl⟩⟩))⟩⟩

theorem reports_tags {j : Query X Z J} (hl : j.last ∈ N) (hp : (j.pat : Set X) ⊆ Iio j.last)
    (hr : Bare N (B₀ : Set Z) j.bare) {p : Cond _ R} {x : Answer A L X Z J U}
    (m : x ∈ (M.all j).output p) :
    let out := (V.reports M G cov N B₀).output p
    plan x.recd ∈ out ∧ factor x.aux ∈ out ∧
    ∀ y ∈ x.localStep.nodes, raw ((H.language D).name (V.node y)) ∈ out ∧
      ∀ z ∈ x.localStep.dec y, raw (V.item z) ∈ out :=
  V.report_tags (V.reports_mem M G cov N B₀ hl hp hr m)

end
end Moore.Iteration.Chart
