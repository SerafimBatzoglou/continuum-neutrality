import PaperII.SemiCodes

/-! # Ground-valued names and the expanded model

Represent a name by a function constant below each of a dense set
of prefixes. Values elsewhere are irrelevant. This presentation
allows direct composition with ground Skolem operations. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

def Stable (W : Run L) (A : Set (Stage θ)) {X : Type} (g : Whole L → X) (r : Whole L) :=
  ∀ p, Le W A p r → g p = g r

theorem Stable.down {X : Type} {g : Whole L → X} (h : Stable W A g r)
    (l : Le W A p r) : Stable W A g p :=
  fun _ e => (h _ (e.trans l)).trans (h p l).symm

abbrev Label (W : Run L) (A : Set (Stage θ)) :=
  {g : Whole L → Cell L // Dense W A {p | Stable W A g p}}

def const (W : Run L) (A : Set (Stage θ)) (x : Cell L) : Label W A :=
  ⟨fun _ => x,fun p => ⟨p,fun _ _ => rfl,Le.self _ _ _⟩⟩

def read (r : Whole L) (g : Label W A) := g.val r

namespace Codes
variable (c : Codes L)

def tag (W : Run L) (A : Set (Stage θ)) (g : Label W A) := c.label g.val

theorem inj (W : Run L) (A : Set (Stage θ)) : Function.Injective (c.tag W A) :=
  fun _ _ h => Subtype.ext (c.label.injective h)

def expand (W : Run L) (A : Set (Stage θ)) (r : Whole L) (m : Model L) :=
  read (W := W) (A := A) r '' (c.tag W A ⁻¹' m)

def Settled (W : Run L) (A : Set (Stage θ)) (r : Whole L) (m : Model L) :=
  ∀ g : Label W A, c.tag W A g ∈ m → Stable W A g.val r

theorem mono (W : Run L) (A) (r) : Monotone (c.expand W A r) :=
  fun _ _ h => image_mono (preimage_mono h)

theorem small (W : Run L) (A) (r) (h : m.Countable) : (c.expand W A r m).Countable :=
  (h.preimage (c.inj W A)).image _

theorem base (W : Run L) (A) : Often fun m => ∀ r, m ⊆ c.expand W A r m := by
  have h := visit (Function.injective_id (α := Cell L)) fun x =>
    Often.include_one (c.tag W A (const W A x))
  exact h.mono fun _ e _ x y => ⟨const W A x,e x y,rfl⟩

theorem stays (h : c.Settled W A r m) (l : Le W A p r) :
    c.expand W A p m = c.expand W A r m :=
  image_congr fun g y => h g y _ l

theorem settle (a : Lower A) (tot : @Neutral.ListStep.Prefix.Total _ (W.order A))
    (h : m.Countable) (r : Whole L) : ∃ t, c.Settled W A t m ∧ Le W A t r := by
  let G := c.tag W A ⁻¹' m
  have : Countable G := (h.preimage (c.inj W A)).to_subtype
  let _ := W.order A
  let E (g : G) := {p : Plan L A | Stable W A g.val.val p.send}
  have den (g : G) : Neutral.ListStep.Prefix.Dense (E g) := by
    intro p
    obtain ⟨q,k,l⟩ := g.val.property p.send
    have u := (restrict_iff a).mpr l
    rw [restrict_send] at u
    refine ⟨_,u,Stable.down k ((restrict_iff a).mp ?_)⟩
    rw [restrict_send]
  obtain ⟨t,l,x⟩ := Neutral.ListStep.Prefix.together tot E den (restrictPlan A r)
  refine ⟨t.send,?_,(restrict_iff a).mp (by rwa [restrict_send])⟩
  intro g y
  obtain ⟨p,k,o⟩ := x ⟨g,y⟩
  exact Stable.down k ((restrict_iff a).mp (by rwa [restrict_send,restrict_send]))

end Codes

theorem list_dense (l : List (Label W A)) : ∀ r : Whole L,
    ∃ t, Le W A t r ∧ Stable W A (fun u => l.map (read u)) t := by
  induction l with
  | nil => exact fun r => ⟨r,Le.self _ _ _,fun _ _ => rfl⟩
  | cons g l ih =>
    intro r
    obtain ⟨p,h,k⟩ := g.property r
    obtain ⟨t,b,v⟩ := ih p
    exact ⟨t,b.trans k,fun u e => congrArg₂ List.cons (Stable.down h b u e) (v _ e)⟩

def composed (l : List (Label W A)) (f : List (Cell L) → Cell L) : Label W A :=
  ⟨fun u => f (l.map (read u)),fun p => by
    obtain ⟨t,k,v⟩ := list_dense l p
    exact ⟨t,fun _ e => congrArg f (v _ e),k⟩⟩

theorem from_list {X Y : Type} {f : X → Y} {s : Set X} (l : List Y)
    (h : ∀ x ∈ l, x ∈ f '' s) :
    ∃ w : List X, (∀ y ∈ w, y ∈ s) ∧ w.map f = l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨a,u,rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨b,o,rfl⟩ := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    exact ⟨a::b,by simpa [u] using o,rfl⟩

namespace Codes
variable (c : Codes L)
open Moore.Iteration.Skolem (Rule Outputs extend extend_closed)

theorem operation (W : Run L) (A) (f : List (Cell L) → Cell L) :
    Often fun m => ∀ r l, (∀ x ∈ l, x ∈ c.expand W A r m) → f l ∈ c.expand W A r m := by
  let g : List (Label W A) → Outputs (Cell L) :=
    fun l => ⟨{c.tag W A (composed l f)},countable_singleton _⟩
  refine ⟨extend (List.map (c.tag W A)) g,?_⟩
  intro m _ h r l w
  obtain ⟨u,k,rfl⟩ := from_list l w
  refine ⟨composed u f,?_,rfl⟩
  apply extend_closed (List.map_injective_iff.mpr (c.inj W A)) h u _ (mem_singleton _)
  intro x e
  obtain ⟨v,y,rfl⟩ := List.mem_map.mp e
  exact k _ y

theorem closed (W : Run L) (A) {P : Model L → Prop} (o : Often P) :
    Often fun m => ∀ r, P (c.expand W A r m) := by
  obtain ⟨g,h⟩ := o
  let x := plan (Plan.blank L univ)
  have rep (l : List (Cell L)) : ∃ f : ℕ → Cell L, (g l).val ⊆ range f := by
    obtain ⟨f,e⟩ := ((g l).property.insert x).exists_eq_range ⟨x,mem_insert _ _⟩
    exact ⟨f,(subset_insert _ _).trans e.subset⟩
  choose f hf using rep
  have k := Often.count fun i : ℕ => c.operation W A (fun l => f l i)
  refine (k.and (Often.all fun _ y => y)).mono ?_
  rintro m ⟨u,cnt⟩ r
  apply h _ (c.small W A r cnt)
  intro l a b y
  obtain ⟨i,rfl⟩ := hf l y
  exact u i r l a

def iter (W : Run L) (P : Model L → Prop) : ℕ → Model L → Prop
  | 0 => P
  | n+1 => fun m => ∀ A ∈ spans m, ∀ r, iter W P n (c.expand W A r m)

theorem lift_closed (W : Run L) {P : Model L → Prop} (h : Often P) :
    ∃ ok : Model L → Prop, Often ok ∧ (∀ m, ok m → P m) ∧
      ∀ m, ok m → ∀ A ∈ spans m, ∀ r, ok (c.expand W A r m) := by
  have o (n) : Often (c.iter W P n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact visit (si (L := L)) fun A => c.closed W A ih
  exact ⟨_,Often.count o,fun _ k => k 0,fun _ k A a r n => k (n+1) A a r⟩

end Codes

end Outer

end
end PaperII.Towers
