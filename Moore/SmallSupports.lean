import Moore.NamedColoring
import Continuum.IterationCodes

/-!
# Small closed subiterations and names

The actual raw lists have at most ℵ₁ entries. Starting with the
coordinates in one such list, iterate the dependency operation ω times.
Every list on the resulting closed set reads exactly the same Boolean
values through the restriction projection, and this closed order has
size at most ℵ₁.
-/

namespace Moore.FS

open Set Cardinal
open Continuum (CCC Value antichain)
open Continuum.Delta (union_bound)
open Continuum.Iteration.ListName (prod)

variable {I X L : Type} {τ : Cardinal.{0}}

abbrev FinGraph (I X : Type) := {g : Graph I X // g.Finite}
abbrev Word (I X L : Type) := {w : Set (L × FinGraph I X) // #w ≤ ℵ₁}

theorem finite_graphs (inf : ℵ₀ ≤ τ) (hi : #I ≤ τ) (hx : #X ≤ τ) :
    #(FinGraph I X) ≤ τ := by
  classical
  let f (g : FinGraph I X) := g.property.toFinset
  have inj : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    ext z
    exact (g.property.mem_toFinset (a := z)).symm.trans
      ((show z ∈ f g ↔ z ∈ f h by rw [e]).trans h.property.mem_toFinset)
  exact (mk_le_of_injective inj).trans ((mk_le_of_surjective List.toFinset_surjective).trans
    ((mk_list_le_max _).trans (max_le inf (prod inf hi hx))))

theorem word_bound (inf : ℵ₁ ≤ τ) (pow : τ ^ ℵ₁ = τ)
    (hi : #I ≤ τ) (hx : #X ≤ τ) (hl : #L ≤ τ) : #(Word I X L) ≤ τ := by
  have h := aleph0_lt_aleph_one.le.trans inf
  exact (mk_bounded_set_le _ _).trans ((power_le_power_right
    (max_le (prod h hl (finite_graphs h hi hx)) h)).trans_eq pow)

def used (w : Word I X L) : Set I := ⋃ z : w.val, Prod.fst '' z.val.2.val

theorem used_bound (w : Word I X L) : #(used w) ≤ ℵ₁ :=
  union_bound aleph0_lt_aleph_one.le w.property fun z =>
    (lt_aleph0_iff_set_finite.mpr (z.val.2.property.image _)).le.trans aleph0_lt_aleph_one.le

variable [LinearOrder I] {D : Plan I X} {A B : Set I}

theorem cond_size (inf : ℵ₀ ≤ τ) (hi : #B ≤ τ) (hx : #X ≤ τ) : #(Cond D B) ≤ τ := by
  let f : B × X → I × X := fun z => (z.1.val,z.2)
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun z : I × X => z.2) eq)
  let enc (p : Cond D B) : FinGraph B X := ⟨f ⁻¹' p.graph,p.fin.preimage inj.injOn⟩
  have eq (p : Cond D B) : f '' (enc p).val = p.graph := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hz
      exact ⟨(⟨z.1,p.dom z hz⟩,z.2),hz,rfl⟩
  have h : Function.Injective enc := by
    intro p q e
    apply Cond.ext
    rw [← eq p,← eq q,e]
  exact (mk_le_of_injective h).trans (finite_graphs inf hi hx)

def Nice (D : Plan I X) :=
  ∀ i x y, (D.terms i x y).Countable ∧ ∀ g ∈ D.terms i x y, g.Finite

def deps (D : Plan I X) (i : I) : Set I :=
  ⋃ v : X × X, ⋃ t : D.terms i v.1 v.2, Prod.fst '' t.val

theorem deps_small (h : Nice D) (hx : #X ≤ ℵ₁) (i : I) : #(deps D i) ≤ ℵ₁ := by
  have inf := aleph0_lt_aleph_one.{0}.le
  apply union_bound inf (prod inf hx hx)
  intro v
  have tc := le_aleph0_iff_set_countable.mpr (h i v.1 v.2).1
  apply union_bound inf (tc.trans inf)
  intro t
  exact (lt_aleph0_iff_set_finite.mpr (((h i _ _).2 t t.property).image _)).le.trans inf

theorem deps_inside (b : Closed D B) {i : I} (hi : i ∈ B) : deps D i ⊆ B := by
  intro j m
  obtain ⟨v,t,z,hz,rfl⟩ := mem_iUnion₂.mp m
  exact b i hi _ _ t t.property z hz

theorem closed_hull (h : Nice D) (hx : #X ≤ ℵ₁) (b : Closed D B) {s : Set I}
    (inc : s ⊆ B) (small : #s ≤ ℵ₁) :
    ∃ A, s ⊆ A ∧ A ⊆ B ∧ Closed D A ∧ #A ≤ ℵ₁ := by
  let seq : ℕ → Set I := Nat.rec s (fun _ t => ⋃ i : t, deps D i)
  have bound (n) : seq n ⊆ B ∧ #↥(seq n) ≤ ℵ₁ := by
    induction n with
    | zero => exact ⟨inc,small⟩
    | succ n ih =>
      exact ⟨iUnion_subset (fun i : seq n => deps_inside b (ih.1 i.property)),
        union_bound aleph0_lt_aleph_one.le ih.2 (fun i => deps_small h hx i.val)⟩
  refine ⟨⋃ n, seq n,subset_iUnion seq 0,iUnion_subset (fun n => (bound n).1),?_,
    union_bound aleph0_lt_aleph_one.le (mk_nat.le.trans aleph0_lt_aleph_one.le)
      (fun n => (bound n).2)⟩
  intro i hi x y t ht z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hi
  have d : z.1 ∈ deps D i := mem_iUnion₂.mpr ⟨(x,y),⟨t,ht⟩,z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨(⟨i,hn⟩ : seq n),d⟩⟩

def hit (w : Word I X L) (l : L) (p : Cond D B) :=
  ∃ g : FinGraph I X, (l,g) ∈ w.val ∧ g.val ⊆ p.graph

def readWord (D : Plan I X) (B : Set I) (w : Word I X L) (l : L) : Value (Cond D B) :=
  Value.close (hit w l)

theorem read_restrict (a : Closed D A) (ab : A ⊆ B) {w : Word I X L} (inside : used w ⊆ A)
    (l : L) (p : Cond D B) :
    (readWord D B w l).atCond p ↔ (readWord D A w l).atCond (restrictTo a p) := by
  constructor
  · intro d q hq
    obtain ⟨r,u,e⟩ := (project a ab).lift _ _ hq
    obtain ⟨s,v,g,m,sub⟩ := d r u
    refine ⟨restrictTo a s,e ▸ restrict_mono a v,g,m,?_⟩
    intro z hz
    exact ⟨sub hz,inside (mem_iUnion.mpr ⟨⟨(l,g),m⟩,z,hz,rfl⟩)⟩
  · intro d q hq
    obtain ⟨r,u,g,m,sub⟩ := d _ (restrict_mono a hq)
    obtain ⟨s,v,e⟩ := (project a ab).lift _ _ u
    refine ⟨s,v,g,m,?_⟩
    rw [← e] at sub
    exact fun _ h => (sub h).1

theorem word_for (cc : CCC (Cond D B)) (hl : #L ≤ ℵ₁) (x : L → Value (Cond D B)) :
    ∃ w : Word I X L, used w ⊆ B ∧ readWord D B w = x := by
  choose T sub anti pred using fun l => antichain {p | (x l).atCond p}
  let Z := Σ l, ↥(T l)
  have sz : #Z ≤ ℵ₁ := by
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    apply (mul_le_mul' hl _).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
    exact ciSup_le' fun l =>
      (le_aleph0_iff_set_countable.mpr (cc _ (anti l))).trans aleph0_lt_aleph_one.le
  let enc (z : Z) : L × FinGraph I X := (z.1,⟨z.2.val.graph,z.2.val.fin⟩)
  let w : Word I X L := ⟨range enc,mk_range_le.trans sz⟩
  refine ⟨w,?_,?_⟩
  · intro i hi
    obtain ⟨z,g,hg,rfl⟩ := mem_iUnion.mp hi
    obtain ⟨⟨l,p⟩,he⟩ := z.property
    rw [← he] at hg
    exact p.val.dom _ hg
  funext l
  apply Value.ext
  intro p
  constructor
  · intro d
    apply (x l).regular
    intro q hq
    obtain ⟨r,u,g,⟨⟨j,t⟩,e⟩,le⟩ := d q hq
    have same : j = l := congrArg Prod.fst e
    subst j
    have gg : (⟨t.val.graph,t.val.fin⟩ : FinGraph I X) = g := congrArg Prod.snd e
    subst g
    exact ⟨r,u,(x l).down le (sub l t.property)⟩
  · intro hp q hq
    obtain ⟨r,hr,s,u,v⟩ := pred l q ((x l).down hq hp)
    exact ⟨s,u,⟨r.graph,r.fin⟩,⟨⟨l,r,hr⟩,rfl⟩,v⟩

/-- A nice ccc plan reflects any ℵ₁-indexed Boolean name to a complete
subiteration of size at most ℵ₁, with equality on every full condition. -/
theorem capture (h : Nice D) (hx : #X ≤ ℵ₁) (b : Closed D B) (cc : CCC (Cond D B))
    (hl : #L ≤ ℵ₁) (x : L → Value (Cond D B)) :
    ∃ A, A ⊆ B ∧ ∃ a : Closed D A, #(Cond D A) ≤ ℵ₁ ∧ CCC (Cond D A) ∧
      ∃ y : L → Value (Cond D A), ∀ l p, (x l).atCond p ↔ (y l).atCond (restrictTo a p) := by
  obtain ⟨w,inc,rfl⟩ := word_for cc hl x
  obtain ⟨A,ha,ab,a,small⟩ := closed_hull h hx b inc (used_bound w)
  exact ⟨A,ab,a,cond_size aleph0_lt_aleph_one.le small hx,restrict_ccc a ab cc,
    readWord D A w,read_restrict a ab ha⟩

end Moore.FS
