import PaperII.HighPathDemand
import Mathlib.Order.Filter.CountableInter

/-! # Countable generic evaluations at a prefix

A valid point need only meet the countably many dense sets occurring
in a given evaluation. Local truth below a dense collection of conditions
is still generic truth, by combining the lists along an antichain.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}

open HighPath.NamedGame (DenseFrom sequence)
abbrev Point (P : Type) := Set P

structure Base (p : P) (G : Point P) : Prop where
  mem : p ∈ G
  up : ∀ ⦃x y⦄, x ∈ G → x ≤ y → y ∈ G
  dir : ∀ ⦃x y⦄, x ∈ G → y ∈ G → ∃ z ∈ G, z ≤ x ∧ z ≤ y

def hits (G : Point P) (D : Set (Set P)) := ∀ d ∈ D, ∃ y ∈ G, y ∈ d

def generic (p : P) : Filter (Point P) where
  sets := {s | ∃ D, D.Countable ∧ (∀ d ∈ D, DenseFrom p d) ∧
    ∀ G, Base p G → hits G D → G ∈ s}
  univ_sets := ⟨∅,countable_empty,by simp,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro x y ⟨D,c,d,h⟩ l
    exact ⟨D,c,d,fun G b k => l (h G b k)⟩
  inter_sets := by
    rintro x y ⟨D,c,d,h⟩ ⟨E,k,e,l⟩
    exact ⟨D ∪ E,c.union k,fun s t => t.elim (d s) (e s),fun G b g =>
      ⟨h G b (fun u m => g _ (.inl m)),l G b (fun u m => g _ (.inr m))⟩⟩

theorem generic_iff {h : Point P → Prop} :
    (∀ᶠ G in generic p, h G) ↔
      ∃ D, D.Countable ∧ (∀ d ∈ D, DenseFrom p d) ∧
        ∀ G, Base p G → hits G D → h G := Iff.rfl

instance (p : P) : CountableInterFilter (generic p) := by
  constructor
  intro S c h
  have a (s : S) := (generic_iff (h := fun G => G ∈ s.val)).mp (h _ s.property)
  choose D t d k using a
  have := c.to_subtype
  refine ⟨⋃ s, D s,countable_iUnion t,?_,?_⟩
  · intro u m
    obtain ⟨s,l⟩ := mem_iUnion.mp m
    exact d s u l
  intro G b w s m
  exact k ⟨s,m⟩ G b (fun u l => w u (mem_iUnion.mpr ⟨_,l⟩))

instance (p : P) : (generic p).NeBot := by
  refine neBot_iff.mpr ?_
  intro l
  have h : ∀ᶠ _ in generic p, False := by rw [l]; simp
  obtain ⟨D,c,d,k⟩ := generic_iff.mp h
  obtain ⟨z⟩ := sequence c d
  apply k {x | ∃ n, z.point n ≤ x} ⟨⟨0,z.base _⟩,?_,?_⟩
  · intro u m
    obtain ⟨n,t⟩ := z.meets u m
    exact ⟨_,⟨n,le_rfl⟩,t⟩
  · rintro x y ⟨n,t⟩ l
    exact ⟨n,t.trans l⟩
  rintro x y ⟨n,b⟩ ⟨m,t⟩
  exact ⟨_,⟨max n m,le_rfl⟩,(z.down (le_max_left ..)).trans b,(z.down (le_max_right ..)).trans t⟩

theorem generic_mono (l : q ≤ p) : generic q ≤ generic p := by
  rintro s ⟨D,c,d,h⟩
  exact ⟨D,c,fun x u y v => d x u y (v.trans l),
    fun G b => h G ⟨b.up b.mem l,b.up,b.dir⟩⟩

theorem base (p : P) : ∀ᶠ G in generic p, Base p G :=
  generic_iff.mpr ⟨∅,countable_empty,by simp,fun _ b _ => b⟩

theorem meet {d : Set P} (u : DenseFrom p d) : ∀ᶠ G in generic p, ∃ y ∈ G, y ∈ d :=
  generic_iff.mpr ⟨{d},countable_singleton _,by simpa,fun _ _ h => h _ (mem_singleton _)⟩

theorem local_generic {h : Point P → Prop}
    (s : ∀ q ≤ p, ∃ r ≤ q, ∀ᶠ G in generic r, h G) :
    ∀ᶠ G in generic p, h G := by
  let A := {r : P | r ≤ p ∧ ∀ᶠ G in generic r, h G}
  obtain ⟨B,k,t,d⟩ := antichain A
  have many (b : B) : ∃ D : ℕ → Set P, (∀ n, DenseFrom b.val (D n)) ∧
      ∀ G, Base b.val G → (∀ n, ∃ y ∈ G, y ∈ D n) → h G := by
    obtain ⟨D,c,v,u⟩ := generic_iff.mp (k b.property).2
    obtain ⟨f,m⟩ := (c.insert univ).exists_eq_range (insert_nonempty _ _)
    refine ⟨f,?_,?_⟩
    · intro n
      rcases show f n ∈ insert univ D by rw [m]; exact mem_range_self n with w|w
      · rw [w]
        exact fun _ _ => ⟨_,le_rfl,trivial⟩
      exact v _ w
    intro G g l
    apply u G g
    intro e o
    obtain ⟨n,rfl⟩ := mem_range.mp (show e ∈ range f by rw [← m]; exact .inr o)
    exact l n
  choose f a z using many
  let E (n : ℕ) := {r | ∃ b : B, r ≤ b.val ∧ r ∈ f b n}
  have dense (n) : DenseFrom p (E n) := by
    intro q l
    obtain ⟨r,m,u⟩ := s _ l
    obtain ⟨b,y,x,v,w⟩ := d r ⟨m.trans l,u⟩
    obtain ⟨g,j,i⟩ := a ⟨b,y⟩ n x w
    exact ⟨g,j.trans (v.trans m),⟨b,y⟩,j.trans w,i⟩
  have hits' := eventually_countable_forall.mpr fun n => meet (dense n)
  filter_upwards [base p,hits'] with G b g
  obtain ⟨x,e,i,l,_⟩ := g 0
  have k := b.up e l
  apply z i G ⟨k,b.up,b.dir⟩
  intro n
  obtain ⟨y,w,j,v,u⟩ := g n
  have eq : i = j := Subtype.ext (by
    by_contra ne
    obtain ⟨a,_,g,h⟩ := b.dir k (b.up w v)
    exact t i.property j.property ne ⟨a,g,h⟩)
  exact ⟨y,w,by rwa [eq]⟩

def push (π : Projection P Q) (G : Point P) : Point Q :=
  {y | ∃ x ∈ G, π.proj x ≤ y}

theorem projection (π : Projection P Q) (p : P) :
    Tendsto (push π) (generic p) (generic (π.proj p)) := by
  rintro s ⟨D,c,d,h⟩
  let E (u : Set Q) := {y | ∃ z ∈ u, π.proj y ≤ z}
  refine generic_iff.mpr ⟨E '' D,c.image _,?_,?_⟩
  · rintro _ ⟨u,w,rfl⟩ x l
    obtain ⟨z,m,k⟩ := d _ w _ (π.mono l)
    obtain ⟨y,b,a⟩ := π.lift _ _ m
    exact ⟨y,b,z,k,a⟩
  intro G b k
  apply h (push π G) ⟨⟨_,b.mem,le_rfl⟩,?_,?_⟩
  · intro u m
    obtain ⟨y,t,z,g,l⟩ := k _ (mem_image_of_mem _ m)
    exact ⟨z,⟨y,t,l⟩,g⟩
  · rintro _ _ ⟨x,m,v⟩ l
    exact ⟨x,m,v.trans l⟩
  rintro _ _ ⟨x,m,v⟩ ⟨y,k,w⟩
  obtain ⟨r,g,i,j⟩ := b.dir m k
  exact ⟨_,⟨r,g,le_rfl⟩,(π.mono i).trans v,(π.mono j).trans w⟩

end
end PaperII.HighRandom
