import PaperII.CHFirstWindows

/-! # Terms in finitely many ordinal parameters

Evaluation is local to a cone of the prefix. A value is admitted only
when every strengthening gives the same answer. Concatenating terms
requires only finite lists and a splitting point.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}

abbrev Term (P X Y : Type) := List X → P → Y

def Uses (E : Set X) (l : List X) := ∀ x ∈ l, x ∈ E

theorem Uses.mono {E F : Set X} {l : List X} (h : Uses E l) (s : E ⊆ F) :
    Uses F l := fun i k => s (h i k)

theorem Uses.append {E : Set X} {l r : List X} (h : Uses E l) (k : Uses E r) :
    Uses E (l ++ r) := fun _ m => (List.mem_append.mp m).elim (h _) (k _)

def spread (x : X) : List Bool → List X → List X
  | [], _ => []
  | true :: t, l => x :: spread x t l
  | false :: t, y :: l => y :: spread x t l
  | false :: _, [] => []

theorem split {E : Set X} {x : X} {l : List X} (h : Uses (insert x E) l) :
    ∃ (t : List Bool) (r : List X), Uses E r ∧ spread x t r = l := by
  induction l with
  | nil => exact ⟨[],[],by simp [Uses],rfl⟩
  | cons y l ih =>
    obtain ⟨t,r,k,u⟩ := ih fun a b => h a (List.mem_cons_of_mem _ b)
    rcases h y (List.mem_cons_self ..) with rfl|m
    · exact ⟨true :: t,r,k,by rw [spread,u]⟩
    exact ⟨false :: t,y :: r,fun a g => (List.mem_cons.mp g).elim (fun l => l.symm ▸ m) (k _),
      by rw [spread,u]⟩

def tuples (E : Set X) := {l : List X | Uses E l}

theorem tuples_small {E : Set X} (c : E.Countable) : (tuples E).Countable := by
  have := c.to_subtype
  apply (countable_range (fun l : List E => l.map Subtype.val)).mono
  intro l k
  exact ⟨l.attach.map (fun x => (⟨x.val,k x.val x.property⟩ : E)),by simp [Function.comp_def]⟩

variable [Preorder P] {p q : P} {F G : Set (Term P X Y)} {E A : Set X} {y : Y}

def Eval (F : Set (Term P X Y)) (E : Set X) (p : P) :=
  {y | ∃ f ∈ F, ∃ l, Uses E l ∧ ∀ q ≤ p, f l q = y}

namespace Eval

theorem mono (f : F ⊆ G) (e : E ⊆ A) : Eval F E p ⊆ Eval G A p := by
  rintro _ ⟨g,k,l,u,v⟩
  exact ⟨g,f k,l,u.mono e,v⟩

theorem down (l : q ≤ p) : Eval F E p ⊆ Eval F E q := by
  rintro _ ⟨g,k,b,u,v⟩
  exact ⟨g,k,b,u,fun r h => v r (h.trans l)⟩

theorem small (f : F.Countable) (e : E.Countable) (p : P) : (Eval F E p).Countable := by
  apply (f.biUnion fun t _ => (tuples_small e).image (fun l => t l p)).mono
  rintro y ⟨t,k,l,u,v⟩
  exact mem_iUnion₂.mpr ⟨t,k,l,u,v p le_rfl⟩

theorem finite (h : y ∈ Eval F E p) : ∃ s : Finset X, ↑s ⊆ E ∧ y ∈ Eval F (↑s) p := by
  obtain ⟨f,k,l,u,v⟩ := h
  exact ⟨l.toFinset,fun _ h => u _ (List.mem_toFinset.mp h),
    f,k,l,fun _ h => List.mem_toFinset.mpr h,v⟩

end Eval

def FixedOn (F : Set (Term P X Y)) (E : Set X) :=
  ∀ f ∈ F, ∀ l, Uses E l → ∃ g ∈ F, f l = g []

omit [Preorder P] in
theorem FixedOn.nil (F : Set (Term P X Y)) : FixedOn F ∅ := by
  intro f k l u
  cases l with
  | nil => exact ⟨f,k,rfl⟩
  | cons x xs => exact (u x (List.mem_cons_self ..)).elim

omit [Preorder P] in
theorem FixedOn.sub (h : FixedOn F E) (s : A ⊆ E) : FixedOn F A :=
  fun f k l u => h f k l (u.mono s)

omit [Preorder P] in
theorem FixedOn.add {x : X} (h : FixedOn F E)
    (w : ∀ f ∈ F, ∀ t : List Bool, ∀ l, Uses E l → ∃ g ∈ F, f (spread x t l) = g l) :
    FixedOn F (insert x E) := by
  intro f k l u
  obtain ⟨t,r,c,rfl⟩ := split u
  obtain ⟨g,b,z⟩ := w f k t r c
  obtain ⟨v,d,o⟩ := h g b r c
  exact ⟨v,d,z.trans o⟩

end
end PaperII.CHFirst
