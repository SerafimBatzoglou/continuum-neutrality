import PaperII.HighSecondProfile

/-! # The actual key and its countable reader

Each field mentions finitely many labels. Filling all labels used below
a given height settles that part of the key simultaneously. Each target
is chosen canonically from the corresponding initial segment, allowing
one partial numbering to witness all decisions it has made.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Moore.PsiBool (lv lev lv_lt lv_lev)
open Moore.Reading
open Ordinal

namespace Registry

def rows (y : Registry) : Tuple.Field → Prop
  | .domain i => ∃ t, (i,Sum.inl t) ∈ y.data
  | .order i j => ∃ s t, (i,Sum.inl s) ∈ y.data ∧ (j,Sum.inl t) ∈ y.data ∧ s.Below t
  | .stored s n d i => ∃ t x, (s,Sum.inl t) ∈ y.data ∧ (i,Sum.inr x) ∈ y.data ∧
      x ∈ t.store (n,d)
  | .edge s n d i j => ∃ t x z, (s,Sum.inl t) ∈ y.data ∧ (i,Sum.inr x) ∈ y.data ∧
      (j,Sum.inr z) ∈ y.data ∧ x ∈ t.store (n,d) ∧ z ∈ t.store (n,d) ∧ x.Same z

def uses : Tuple.Field → Set Level
  | .domain i => {i}
  | .order i j => {i,j}
  | .stored s _ _ i => {s,i}
  | .edge s _ _ i j => {s,i,j}

theorem finite (f) : (uses f).Finite := by cases f <;> simp [uses]

theorem transfer {y z : Registry} {f : Tuple.Field}
    (h : ∀ i ∈ uses f, ∀ x, (i,x) ∈ y.data → (i,x) ∈ z.data) (m : rows y f) : rows z f := by
  cases f with
  | domain i =>
    obtain ⟨t,a⟩ := m
    exact ⟨t,h i (by simp [uses]) _ a⟩
  | order i j =>
    obtain ⟨s,t,a,b,l⟩ := m
    exact ⟨s,t,h i (by simp [uses]) _ a,h j (by simp [uses]) _ b,l⟩
  | stored s n d i =>
    obtain ⟨t,x,a,b,l⟩ := m
    exact ⟨t,x,h s (by simp [uses]) _ a,h i (by simp [uses]) _ b,l⟩
  | edge s n d i j =>
    obtain ⟨t,x,r,a,b,c,l⟩ := m
    exact ⟨t,x,r,h s (by simp [uses]) _ a,h i (by simp [uses]) _ b,h j (by simp [uses]) _ c,l⟩

def key (y : Registry) : Key := Tuple.pack (rows y)
theorem mono {y z : Registry} (l : z ≤ y) : key y ⊆ key z :=
  image_mono fun _ h => transfer (fun _ _ _ m => l m) h

def decided (y : Registry) (δ : O) := ∀ z ≤ y, ∀ j < lev δ, j ∈ key z ↔ j ∈ key y

theorem decide (y : Registry) (δ : O) : ∃ z ≤ y, decided z δ := by
  let U := Tuple.position ⁻¹' Iio (lev δ)
  have cnt : U.Countable := (initial_countable _).preimage Tuple.position.injective
  obtain ⟨z,l,h⟩ := Roster.fill history_large y (cnt.biUnion (fun f _ => (finite f).countable))
  refine ⟨z,l,?_⟩
  intro u k j m
  refine ⟨?_,fun a => mono k a⟩
  rintro ⟨f,a,rfl⟩
  refine ⟨f,transfer ?_ a,rfl⟩
  intro i mi x mx
  obtain ⟨v,b⟩ := h i (mem_iUnion₂.mpr ⟨f,m,mi⟩)
  rw [u.single mx (k b)]
  exact b

def clip (y : Registry) (δ : O) := key y ∩ Iio (lev δ)
def word (y : Registry) (δ : O) := (Coding.targets (clip y δ)).choose δ

theorem target {y : Registry} {δ : O} (l : δ < ω₁) (m : Order.IsSuccLimit δ) :
    ∃ f, Check.Presentation (lev δ) (word y δ) (clip y δ) f :=
  (Coding.targets (clip y δ)).choose_spec δ l m

theorem sound (y : Registry) : Coding.Targets (key y) (word y) := by
  intro δ l m
  obtain ⟨f,a,b,c,d,e⟩ := target (y := y) l m
  refine ⟨f,a,b,c,d,?_⟩
  intro n
  exact (show f n ∈ key y ↔ f n ∈ clip y δ from
    ⟨fun h => ⟨h,a n⟩,fun h => h.1⟩).trans (e n)

def reader : Reader Registry where
  word y δ u := decided y δ ∧ u = word y δ
  dense y δ := by
    obtain ⟨z,l,d⟩ := decide y δ
    exact ⟨z,l,_,d,rfl⟩
  lower := by
    rintro y z δ u l ⟨d,rfl⟩
    refine ⟨fun x h j m => (d _ (h.trans l) j m).trans (d _ l j m).symm,?_⟩
    have e : clip z δ = clip y δ :=
      Set.ext fun j => and_congr_left fun m => d _ l j m
    exact congrArg (fun K => (Coding.targets K).choose δ) e.symm
  sound y := ⟨_,_,sound y,fun _ _ m => m.2⟩

end Registry

def concrete (h : Ground.Prepared θ) (l : θ < κ) (pow : κ ^ ℵ₀ ≤ κ) : Program θ κ Registry :=
  ⟨h,l,pow,Registry.reader,registry_size,Roster.closed⟩

end
end PaperII.HighSecond
