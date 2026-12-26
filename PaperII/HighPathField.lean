import PaperII.HighPathGame

/-!
# A winning cone for all finite horizons

The values considered here are names for countable sets of points.
The set of *possible* points can be much larger before the master
condition is chosen. A master of a suitable prefix hull puts every
possibility for internal finite arguments into its countable trace.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame

variable {P X Y : Type} [Preorder P]

structure Field (P X : Type) [Preorder P] where
  see : Finset X → P → Set X
  down : ∀ t p q, q ≤ p → see t q ⊆ see t p
  small : ∀ t p, ∃ q ≤ p, (see t q).Countable
  live : ∀ t p x, x ∈ see t p → ∃ q ≤ p, ∀ r ≤ q, x ∈ see t r

namespace Field
variable (F : Field P X)

def closes (p : P) (M : Set X) :=
  ∀ t : Finset X, ↑t ⊆ M → F.see t p ⊆ M

inductive Token (P X : Type)
  | conditionCode : P → Token P X
  | dense : Set P → Token P X
  | obj : X → Token P X

open Token

omit [Preorder P] in
theorem ci : Function.Injective (conditionCode (P := P) (X := X)) := fun _ _ => conditionCode.inj
omit [Preorder P] in
theorem di : Function.Injective (dense (P := P) (X := X)) := fun _ _ => dense.inj
omit [Preorder P] in
theorem oi : Function.Injective (obj (P := P) (X := X)) := fun _ _ => obj.inj

theorem finite_visit {X Y : Type} {f : X → Y} {R : Finset X → Set Y → Prop}
    (inj : Function.Injective f) (h : ∀ t, Often (R t)) :
    Often fun m => ∀ t : Finset X, ↑t ⊆ f ⁻¹' m → R t m := by
  let E (m : Set Y) := {t : Finset X | ↑t ⊆ f ⁻¹' m}
  have small (m) (c : m.Countable) : (E m).Countable := by
    have : Countable (f ⁻¹' m) := (c.preimage inj).to_subtype
    let k (l : List (f ⁻¹' m)) := (l.map Subtype.val).toFinset
    apply (countable_range k).mono
    intro t b
    let l := t.toList.attach.map fun x => (⟨x.val,b (Finset.mem_toList.mp x.property)⟩ : f ⁻¹' m)
    have eq : l.map Subtype.val = t.toList := by simp only [l,List.map_map,Function.comp_def]; simp
    exact ⟨l,by unfold k; rw [eq,Finset.toList_toFinset]⟩
  apply Often.finite E small _ h
  intro m t b
  exact ⟨f '' (t : Set X),image_subset_iff.mpr b,t.finite_toSet.image _,
    fun _ k => mem_image_of_mem _ k⟩

theorem prepare (proper : PhiTree.Proper P) (p : P) :
    Often fun M : Set X => ∃ q ≤ p, F.closes q M := by
  apply descend (oi (P := P))
  let D (t) := {r | (F.see t r).Countable}
  have step (t) : Often fun m : Set (Token P X) => dense (D t) ∈ m ∧
      ∀ r, conditionCode r ∈ m → r ∈ D t → F.see t r ⊆ obj ⁻¹' m := by
    apply (Often.include_one _).and
    apply visit ci
    intro r
    by_cases h : r ∈ D t
    · exact (Often.include_set ((show (F.see t r).Countable from h).image obj)).mono
        fun _ g _ => image_subset_iff.mp g
    exact Often.all fun _ _ e => (h e).elim
  have a := proper_hulls (ci (X := X)) di proper
  refine ((Often.include_one (conditionCode p)).and (a.and (finite_visit oi step))).mono ?_
  rintro m ⟨h,k,l⟩
  obtain ⟨q,b,g⟩ := k _ h
  refine ⟨q,b,?_⟩
  intro t j x z
  obtain ⟨r,v,w⟩ := F.live t q x z
  obtain ⟨o,u⟩ := l t j
  obtain ⟨s,y,f,i,e,c⟩ := g _ o (fun a => by
    obtain ⟨b,d,h⟩ := F.small t a
    exact ⟨b,h,d⟩) r v
  exact u s y f (F.down t s i c (w _ e))

/-- Close under *all* possible answers. This includes combinations
of answers that need not be mutually compatible. -/
def span (p : P) (V : Set X) := {x | ∀ M, V ⊆ M → F.closes p M → x ∈ M}

theorem le_span (p : P) (V : Set X) : V ⊆ F.span p V :=
  fun _ h _ s _ => s h

theorem span_closed (p : P) (V : Set X) : F.closes p (F.span p V) := by
  intro t h x e M sub c
  exact c _ (fun _ k => h k _ sub c) e

theorem span_mono {p q : P} {V W : Set X} (l : p ≤ q) (h : V ⊆ W) :
    F.span p V ⊆ F.span q W :=
  fun _ u M s c => u M (h.trans s) fun t v => (F.down _ _ _ l).trans (c t v)

end Field

theorem listed {X : Type} {f : X → Y} {R : X → I → Prop}
    (inj : Function.Injective f) (h : ∀ x, ClubFor (R x))
    (up : I → Y) (ui : Function.Injective up) :
    Often fun m : Set Y => ∀ x, f x ∈ m →
      ∀ ν, up ⁻¹' m = Iio ν → Limit ν → R x ν := by
  apply visit inj
  intro x
  obtain ⟨g,b⟩ := h x
  have ou : Often fun m : Set Y => ∀ ξ, up ξ ∈ m → up (g ξ) ∈ m := by
    exact visit ui fun ξ => Often.include_one (up (g ξ))
  refine ou.mono ?_
  intro m c ν e l
  apply b ν l
  intro ξ k
  have u : ξ ∈ up ⁻¹' m := by rw [e]; exact k
  exact show g ξ ∈ Iio ν from e ▸ (show g ξ ∈ up ⁻¹' m from c ξ u)

theorem trace (u : I → Y) (inj : Function.Injective u) (i : I) :
    Often fun m : Set Y => ∃ ν, i < ν ∧ Limit ν ∧ u ⁻¹' m = Iio ν := by
  choose s h using fun x : I => bound (countable_singleton x)
  have a := visit inj fun x => Often.include_one (u (s x))
  have b := visit inj fun x => Often.include_set ((Branches.initial_countable x).image u)
  have c := Often.all (P := fun m : Set Y => m.Countable) fun _ l => l
  refine ((Often.include_one (u i)).and (c.and (a.and b))).mono ?_
  rintro m ⟨k,l,d,e⟩
  obtain ⟨j,hj⟩ := bound (l.preimage inj)
  obtain ⟨ν,v,g⟩ := wellFounded_lt.has_min {x | u x ∉ m}
    ⟨j,fun x => lt_irrefl _ (hj j x)⟩
  have eq : u ⁻¹' m = Iio ν := by
    apply Subset.antisymm
    · intro x b
      change x < ν
      by_contra! q
      rcases lt_or_eq_of_le q with y|rfl
      · exact v (e x b (mem_image_of_mem u y))
      exact v b
    intro x a
    exact Classical.byContradiction (fun z => g x z a)
  have y : i < ν := show i ∈ Iio ν from eq ▸ (show i ∈ u ⁻¹' m from k)
  refine ⟨ν,y,⟨⟨i,y⟩,?_⟩,eq⟩
  intro x q
  have w : x ∈ u ⁻¹' m := by rw [eq]; exact q
  have o : s x ∈ u ⁻¹' m := d x w
  exact ⟨s x,h x x (mem_singleton _),by rwa [eq] at o⟩

theorem avoids {H : I → Track X} (h : Supported H) (x : X) :
    ClubFor fun ν => x ∉ (H ν).gaps := by
  have c : Game.Small (fun _ => ({x} : Set X)) :=
    ⟨fun _ => countable_singleton _,fun _ l _ z => by
      obtain ⟨i,k⟩ := l.1
      exact ⟨i,k,z⟩⟩
  exact (h.gap _ c).mono fun _ v => v x (mem_singleton _)

open Ordinal

variable {a b c : O}
variable (K : Cuts a b c) (F : Field P c.ToType)

def roof (p : P) (ν : I) (s : Cuts.State a b c) :=
  F.span p (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)

def safe (p : P) (ν : I) (s : Cuts.State a b c) :=
  up K.mu.le ⁻¹' roof K F p ν s ⊆ Iio ν ∧
  (∀ x, up K.a_le x ∈ roof K F p ν s → x ∉ s.1.gaps) ∧
  (∀ x, up K.b_le x ∈ roof K F p ν s → x ∉ s.2.1.gaps) ∧
  (∀ x, up (le_refl c) x ∈ roof K F p ν s → x ∉ s.2.2.gaps)

theorem weak (p ν s t) (w : Weaker s t) (z : safe K F p ν t) : safe K F p ν s := by
  have e : roof K F p ν s = roof K F p ν t := by
    unfold roof
    rw [w.1.1,w.2.1.1,w.2.2.1]
  rw [safe,e]
  exact ⟨z.1,fun x k u => z.2.1 x k (w.1.2.2 u),
    fun x k u => z.2.2.1 x k (w.2.1.2.2 u),fun x k u => z.2.2.2 x k (w.2.2.2.2 u)⟩

theorem fixed {k : O} (h : k ≤ c) {H : I → Track k.ToType} (w : Supported H) :
    Often fun m : Set c.ToType => ∀ ν, up h '' (H ν).pts ⊆ m := by
  obtain ⟨s,t,j⟩ := w.fixed
  exact (Often.include_set (t.countable.image (up h))).mono
    fun _ sub ν => by rw [j]; exact sub

theorem base (H : I → Cuts.State a b c) (h : Stable H) :
    Often fun m : Set c.ToType => ∀ ν, up K.mu.le ⁻¹' m = Iio ν → Limit ν →
      ∀ p, F.closes p m → safe K F p ν (H ν) := by
  have a := listed (up_mono K.a_le).injective (avoids h.1) _ (up_mono K.mu.le).injective
  have b := listed (up_mono K.b_le).injective (avoids h.2.1) _ (up_mono K.mu.le).injective
  have d := listed (up_mono (le_refl c)).injective (avoids h.2.2) _ (up_mono K.mu.le).injective
  have e := (fixed K.a_le h.1).and ((fixed K.b_le h.2.1).and (fixed (le_refl c) h.2.2))
  refine (a.and (b.and (d.and e))).mono ?_
  rintro m ⟨u,v,w,r,s,t⟩ ν j l p z
  have pins : K.pins ν (H ν).1.pts (H ν).2.1.pts (H ν).2.2.pts ⊆ m :=
    union_subset (image_subset_iff.mpr j.ge) (union_subset (union_subset (r ν) (s ν)) (t ν))
  have sub : roof K F p ν (H ν) ⊆ m := fun _ u => u m pins z
  exact ⟨(preimage_mono sub).trans j.le,fun x k => u x (sub k) ν j l,
    fun x k => v x (sub k) ν j l,fun x k => w x (sub k) ν j l⟩

theorem strategy_dense (proper : PhiTree.Proper P) (s : #P < Order.cof a.ToType)
    (p : P) (i : I) :
    ∃ q ≤ p, ∃ ν > i, ∀ n, Good (safe K F q ν) initial n := by
  obtain ⟨H,h,k⟩ := catalogue ⟨K.sizes,s⟩ (safe K F) (weak K F)
  have t := Often.count fun n => base K F (H n) (h n)
  have v := (trace _ (up_mono K.mu.le).injective i).and ((F.prepare proper p).and t)
  obtain ⟨_,⟨ν,j,l,u⟩,⟨q,m,g⟩,b⟩ := realize v
  exact ⟨q,m,ν,j,k _ _ (fun n => b n ν u l q g)⟩

end NamedGame

end
end PaperII.HighPath
