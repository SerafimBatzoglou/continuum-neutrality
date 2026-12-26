import PaperII.CHSecondTower
import Neutral.Widths

/-! # One prescription for all tower-generic lower bounds -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

namespace Request
variable {R : Request P} {A : Address}

/-- A sequence of the filtration traces of a tower. The underlying
countable models may be supplied as arbitrary closed sets. -/
structure Tower (R : Request P) (A : Address) (δ : I) where
  level : ℕ → I
  base : ℕ → Set P
  seen : ℕ → Set A.c.ToType
  starts : level 0 = δ
  inc : StrictMono level
  small : (base 1).Countable
  slice : ∀ n, R.Slice A (base n) (level n) (seen n)
  middle : A.middle ∈ seen 0
  first : A.first ∈ seen 0
  second : A.second ∈ seen 0
  next : A.idAt δ ∈ seen 1

namespace Tower
variable (M : R.Tower A δ)

def Generic (r : P) : Prop :=
  Master r (M.base 1) (Decides R.N δ) ∧
  ∀ n, R.Matches A (M.base n) (M.level n) (M.seen n) r

include M in
theorem limit : AtLimit δ := M.starts ▸ (M.slice 0).lim

/-- The diagram was chosen from the ground tower, before seeing
the eventual master. -/
theorem diagram : ∃ D : Diagram A δ, ∀ p, R.on p A → M.Generic p → D.Realizes R.data p := by
  obtain ⟨ν,l,b,h⟩ := tall M.inc
  let L : Ladder ν := ⟨M.level,M.inc,b,h⟩
  let S := ⋃ n, M.seen n
  have cnt : S.Countable := countable_iUnion fun n => (M.slice n).count
  obtain ⟨x,e,m,a,d⟩ := label A cnt
    (mem_iUnion.mpr ⟨0,M.middle⟩) (mem_iUnion.mpr ⟨0,M.first⟩) (mem_iUnion.mpr ⟨0,M.second⟩)
  refine ⟨⟨ν,l,L,S,mem_iUnion.mpr ⟨1,M.next⟩,x,e,m,a,d,M.seen⟩,?_⟩
  intro p t g
  have row (n) := fixed_at t (M.slice n) (g.2 n)
  exact ⟨fixed_union t L l row,row⟩

theorem sparse (tot : Total P) :
    (R.task tot).SparseAt δ (fun r => R.on r A ∧ M.Generic r) := by
  intro η l
  obtain ⟨D,b⟩ := M.diagram
  obtain ⟨C,c⟩ := ladder_exists
  let base := ListStep.points C c M.limit
  let U := Prod.fst '' Prefix.values R.N (M.base 1) δ
  have sm : U.Countable := (count_values R.N M.limit M.small).image _
  obtain ⟨L,e⟩ := (sm.insert base).exists_eq_range ⟨_,mem_insert _ _⟩
  refine ⟨thin base η L,fun i => piece D.real (ListStep.width base i),
    thin_sparse _ _ _,fun _ h => h.1,?_⟩
  rintro f k r ⟨on,g⟩ q u
  obtain ⟨p,h,s⟩ := R.N.decide tot M.limit q
  obtain ⟨y,m⟩ := s
  have v : y.1 ∈ U := mem_image_of_mem _ (captured M.limit g.1 (h.trans u) m)
  obtain ⟨j,jy⟩ := (show y.1 ∈ range L from e ▸ (show y.1 ∈ insert base U from Or.inr v))
  have w : Writes (f ∘ y.1.seq) D.real := by rw [← jy]; exact thin_writes base l L _ f k j
  exact ⟨p,h,Or.inr ⟨A,R.down (h.trans u) on,y,m,D,(b _ on g).down (h.trans u),w⟩⟩
end Tower

theorem sparse_off (tot : Total P) (h : R.Off p) (δ : I) :
    (R.task tot).SparseAt δ (fun r => r ≤ p) :=
  fun _ _ => ⟨∅,zeroPart.words,⟨empty_subset _,fun _ _ => finite_empty.subset inter_subset_left⟩,
    fun _ k => (notMem_empty _ k).elim,fun _ _ _ l q k =>
      ⟨q,le_rfl,R.good_down (Or.inl h) (k.trans l)⟩⟩


def decideInput (R : Request P) : Set P := {p | R.Off p ∨ ∃ A, R.on p A}

theorem decide_dense (R : Request P) : Prefix.Dense R.decideInput := by
  intro p
  by_cases h : R.Off p
  · exact ⟨p,le_rfl,.inl h⟩
  unfold Off at h
  push Not at h
  obtain ⟨q,l,m⟩ := h
  exact ⟨q,l,.inr m⟩

/-- The model supplies a tower of traces for each address it sees.
An inactive address imposes no constraint. -/
theorem common {tot : Total P} {e : Mix.Coding (R.task tot).system E}
    (M : ModelOf e) {G : Set P} (g : CHSecond.Generic M.inside G)
    (dec : R.decideInput ∈ M.demands)
    (tower : ∀ p ∈ M.bases, ∀ A, R.on p A → R.Tower A M.height)
    {x : P × Option E} (m : x ∈ M.names) (b : x.1 ∈ G) :
    ∃ J, ModelOf.Extends M G x J ∧ ∃ a : Option E, ∀ r, (∀ p ∈ G, r ≤ p) →
      (∀ p, ∀ i : p ∈ G, ∀ A, ∀ h : R.on p A, (tower p (g.sub i) A h).Generic r) →
      ∀ y ∈ J, e.order.le (r,a) y := by
  obtain ⟨p,u,off|⟨A,h⟩⟩ := g.hits _ dec R.decide_dense
  · obtain ⟨J,t,a,k⟩ := ModelOf.complete tot g m b (sparse_off tot off M.height)
    exact ⟨J,t,a,fun r l _ => k r l (l p u)⟩
  obtain ⟨J,t,a,k⟩ := ModelOf.complete tot g m b ((tower p (g.sub u) A h).sparse tot)
  exact ⟨J,t,a,fun r l c => k r l ⟨R.down (l p u) h,c p u A h⟩⟩

end Request

end Filter

end
end PaperII.CHSecond
