import PaperII.ACodeGraph
/-! # Presentations of restrictions of a key

The witnesses are a single pool of sets and a ternary relation. Their
interpretation uses one enumeration per countable ordinal. The enumeration
need not be injective. The membership test below, including coverage of
every member, gives the full transitivity clause of Neutral.ALM.presents.
-/
namespace Neutral.ACode
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Ordinal Cardinal Continuum.FiniteHeight
open scoped Classical
noncomputable section

def marked (g : Key) (i : I) : H :=
  pair (val i) (num (if i ∈ g then 1 else 0))

theorem marked_val (g : Key) (i : I) :
    (marked g i).val = ZFSet.pair i.toOrd.val.toZFSet (ALM.mark g i) := by
  have h : (num (if i ∈ g then 1 else 0)).val = ALM.mark g i := by
    by_cases l : i ∈ g <;>
      simp [num,val,number,ToType.toOrd,Continuum.FiniteHeight.ord,ALM.mark,l]
  have single (x : ZFSet.{0}) : ({x,x} : ZFSet.{0}) = {x} := by
    ext
    simp
  simp only [marked,pair,duo,single,h,ZFSet.pair]
  rfl

def Entry (pool rel : H) (δ : I) (i : ℕ) (x : H) : Prop :=
  mem x pool ∧ Has rel (val δ) [num i,x]

def Full (g : Key) (r : Word) (δ : I) (E : ℕ → H → Prop) : Prop :=
  (∀ i, ∃ x, E i x ∧ ∀ y, E i y → y = x) ∧
  (∀ j y, E j y →
    (∀ x, mem x y → ∃ i, ALM.link r i j ∧ E i x) ∧
    (∀ i, ALM.link r i j → ∀ x, E i x → mem x y)) ∧
  (∀ i < δ, ∃ j, r (2*j+1) = true ∧ E j (marked g i)) ∧
  ∀ j, r (2*j+1) = true → ∃ i < δ, E j (marked g i)

def Filled (g : Key) (u : Stream) (pool rel : H) : Prop :=
  ∀ δ, Full g (u δ) δ (Entry pool rel δ)

variable {g : Key} {δ : I} {r : Word} {u : Stream} {E : ℕ → H → Prop}

theorem Full.presents (h : Full g r δ E) : ALM.presents r g δ := by
  obtain ⟨total,ht,hm,hn⟩ := h
  choose e he hu using total
  refine ⟨fun i => (e i).val,?_,?_⟩
  · intro j x
    constructor
    · intro hx
      let t : H := ⟨x,(e j).property.mem hx⟩
      obtain ⟨i,hi,hi'⟩ := (ht j (e j) (he j)).1 t hx
      exact ⟨i,hi,congrArg Subtype.val (hu i t hi').symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact (ht j (e j) (he j)).2 i hi (e i) (he i)
  intro x
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj,hy⟩ := hm i hi
    exact ⟨j,hj,(congrArg Subtype.val (hu j _ hy).symm).trans (marked_val g i)⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,hy⟩ := hn j hj
    exact ⟨i,hi,(congrArg Subtype.val (hu j _ hy).symm).trans (marked_val g i)⟩

theorem enumeration_small {e : ℕ → ALM.V} (h : ALM.transitive r e) (i : ℕ) : In 1 (e i) := by
  have t : (ZFSet.range e).IsTransitive := by
    intro x hx y hy
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨k,_,hk⟩ := (h j y).mp hy
    exact ZFSet.mem_range.mpr ⟨k,hk⟩
  have s := ZFSet.lift_card_range_le (f := e)
  simp only [Cardinal.lift_id,mk_nat] at s
  exact Continuum.Height.inside t (s.trans (aleph0_le_aleph _)) _
    (t _ (ZFSet.mem_range.mpr ⟨i,rfl⟩))

theorem full_of_graph {e : ℕ → ALM.V} (t : ALM.transitive r e)
    (m : ∀ x, ALM.graph g δ x ↔ ∃ i, r (2*i+1) = true ∧ e i = x)
    (p : ∀ i (x : H), E i x ↔ e i = x.val) : Full g r δ E := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact ⟨⟨e i,enumeration_small t i⟩,(p _ _).mpr rfl,fun y hy =>
      Subtype.ext ((p i y).mp hy).symm⟩
  · intro j y hy
    have eq := (p j y).mp hy
    constructor
    · intro x hx
      obtain ⟨i,l,hx'⟩ := (t j x.val).mp (by rw [eq]; exact hx)
      exact ⟨i,l,(p _ _).mpr hx'⟩
    · intro i l x hx
      show x.val ∈ y.val
      rw [← eq]
      exact (t j x.val).mpr ⟨i,l,(p _ _).mp hx⟩
  · intro i hi
    obtain ⟨j,hj,hy⟩ := (m _).mp ⟨i,hi,marked_val g i⟩
    exact ⟨j,hj,(p _ _).mpr hy⟩
  intro j hj
  obtain ⟨i,hi,hy⟩ := (m _).mpr ⟨j,hj,rfl⟩
  exact ⟨i,hi,(p _ _).mpr (hy.trans (marked_val g i).symm)⟩

theorem filled_iff : (∃ pool rel, Filled g u pool rel) ↔ ∀ δ, ALM.presents (u δ) g δ := by
  constructor
  · rintro ⟨_,_,h⟩ δ
    exact (h δ).presents
  intro h
  choose e t m using h
  let f (p : I × ℕ) : H := ⟨e p.1 p.2,enumeration_small (t p.1) p.2⟩
  have s : #(I × ℕ) ≤ base 1 := (Check.Repr.levels.prod Check.Repr.naturals).size
  obtain ⟨pool,hp⟩ := collect f s
  obtain ⟨rel,hr⟩ := collect (fun p : I × ℕ => pair (val p.1) (pair (num p.2) (f p))) s
  refine ⟨pool,rel,fun δ => full_of_graph (t δ) (m δ) ?_⟩
  intro i x
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨⟨d,j⟩,hj⟩ := (hr _).mp h
    obtain ⟨a,b⟩ := pair_inj hj
    obtain ⟨b,c⟩ := pair_inj b
    have eq : d = δ := val_inj a
    have eq' : j = i := (num_eq j i).mp b
    subst d j
    exact congrArg Subtype.val c
  intro hx
  have eq : f (δ,i) = x := Subtype.ext hx
  exact ⟨(hp _).mpr ⟨(δ,i),eq⟩,(hr _).mpr ⟨(δ,i),by rw [eq]; rfl⟩⟩

end
end Neutral.ACode
