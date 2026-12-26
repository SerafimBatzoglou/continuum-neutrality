import PaperII.HighPathMix

/-!
# Closure rules for prefixes

Each represented successor supplies its own club of parameter sets.
Combining their rules only at indices present in the hull gives a
single club for the full run, even when there are uncountably many
possible indices. The resulting parameter type has universe zero.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

open Moore.Iteration.Skolem (Often)

theorem visit {X Y : Type} {R : X → Set Y → Prop} {f : X → Y}
    (inj : Function.Injective f) (h : ∀ x, Often (R x)) :
    Often fun m => ∀ x, f x ∈ m → R x m := by
  exact Often.finite (fun s => f ⁻¹' s) (fun _ c => c.preimage inj)
    (fun _ x k => ⟨{f x},singleton_subset_iff.mpr k,finite_singleton _,mem_singleton _⟩) h

theorem pull_rule {X Y : Type} {R : Set X → Prop} {f : X → Y}
    (inj : Function.Injective f) (h : Often R) :
    Often fun m => R (f ⁻¹' m) := by
  obtain ⟨k,hk⟩ := h
  let E (l : List Y) := {u : List X | u.map f = l}
  have small (l) : (E l).Countable :=
    (countable_singleton l).preimage (List.map_injective_iff.mpr inj)
  have r := Often.indexed (R := fun l m => f '' (k l).val ⊆ m) E small
    (fun l => Often.include_set ((k l).property.image f))
  refine ((Often.all (P := fun m : Set Y => m.Countable) (fun _ c => c)).and r).mono ?_
  rintro m ⟨c,v⟩
  apply hk _ (c.preimage inj)
  intro l b x u
  apply v l _ (mem_image_of_mem _ u)
  refine ⟨l.map f,?_,rfl⟩
  rintro _ h
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp h
  exact b y g

theorem select {X Y : Type} (f : X → Y) (P : X → Prop) :
    Often fun m => (∃ x, P x) → ∃ x, f x ∈ m ∧ P x := by
  by_cases h : ∃ x, P x
  · obtain ⟨x,k⟩ := h
    exact (Often.include_one (f x)).mono fun _ b _ => ⟨x,b,k⟩
  exact Often.all fun _ _ e => (h e).elim

inductive Cell (L : Book θ)
  | plan : Whole L → Cell L
  | many : Set (Whole L) → Cell L
  | time : Stage θ → Cell L
  | span : Set (Stage θ) → Cell L
  | localCell : (i : Stage θ) → Entry L i → Cell L

namespace Cell
variable {L : Book θ}

def plans (m : Set (Cell L)) := plan ⁻¹' m
def groups (m : Set (Cell L)) := many ⁻¹' m
def times (m : Set (Cell L)) := time ⁻¹' m
def spans (m : Set (Cell L)) := span ⁻¹' m
def entries (m : Set (Cell L)) (i) := localCell i ⁻¹' m

theorem pi : Function.Injective (plan (L := L)) := fun _ _ => plan.inj
theorem mi : Function.Injective (many (L := L)) := fun _ _ => many.inj
theorem ti : Function.Injective (time (L := L)) := fun _ _ => time.inj
theorem si : Function.Injective (span (L := L)) := fun _ _ => span.inj
theorem li (i) : Function.Injective (localCell (L := L) i) := by
  intro x y h
  cases h
  rfl

theorem closed (W : Run L) : Often fun m => Closed W (plans m) (groups m) (times m) (spans m) := by
  have cnt := Often.all (P := fun m : Set (Cell L) => m.Countable) fun _ c => c
  have top := Often.include_one (many (L := L) univ)
  have a := visit (pi (L := L)) fun y => Often.include_set (y.small.image time)
  have b := visit (ti (L := L)) fun i => Often.include_one (span (Iio i))
  have c := visit (si (L := L)) fun A => select time (fun i => Iic i = A)
  have d := visit (si (L := L)) fun A => visit si fun B =>
    select time (fun i => i ∈ B ∧ i ∉ A)
  have e := visit (ti (L := L)) fun i => visit si fun B =>
    select time (fun j => j ∈ B ∧ i < j)
  have f := visit (mi (L := L)) fun D => select plan (fun y => y ∈ D)
  have g := visit si fun A => visit si fun B => visit pi fun y => visit mi fun D =>
    Often.include_one (many (project W A B y D))
  refine (cnt.and (top.and (a.and (b.and (c.and (d.and (e.and (f.and g)))))))).mono ?_
  rintro m ⟨sm,t,r,s,u,o,w,h,k⟩
  refine ⟨sm.preimage mi,t,sm.preimage ti,fun y l _ j => r y l (mem_image_of_mem _ j),s,?_,
    fun A z B l n => o A z B l (not_subset.mp n),w,h,k⟩
  intro i q
  obtain ⟨j,p,l⟩ := u _ q ⟨i,rfl⟩
  exact Iic_injective l ▸ p

theorem linked (i : Stage θ) :
    Often fun m : Set (Cell L) => Linked (plans m) (groups m) i (entries m i) := by
  have a := visit (pi (L := L)) fun y => Often.include_one (localCell i (.past (y.cut i)))
  have b := visit (pi (L := L)) fun y => Often.include_one (localCell i (.next (y.view i)))
  have c := visit ((li (L := L) i).comp (show Function.Injective Tag.before from
    fun _ _ => Tag.before.inj)) fun D => Often.include_one (many {y | y.cut i ∈ D})
  have d := visit (mi (L := L)) fun D =>
    Often.include_one (localCell i (.after ((fun y => y.view i) '' D)))
  have e := visit (mi (L := L)) fun D =>
    visit ((li i).comp (show Function.Injective Tag.next from fun _ _ => Tag.next.inj))
      fun x => select plan (fun y => y ∈ D ∧ y.view i = x)
  exact (a.and (b.and (c.and (d.and e)))).mono fun _ ⟨r,s,t,u,v⟩ => ⟨r,s,t,u,v⟩

end Cell

theorem of_often {P X : Type} [Preorder P] (f : P → X) (d : Set P → X)
    (i : Function.Injective f) (h : Often fun m => ∀ p, f p ∈ m → ∃ q ≤ p,
      Generic (inferInstance : Preorder P) (f ⁻¹' m) (d ⁻¹' m) q) : Moore.PhiTree.Proper P := by
  obtain ⟨k,hk⟩ := h
  let g (a : Finset X) := ⋃ l : List a, (k (l.map Subtype.val)).val
  refine ⟨X,f,d,g,i,fun _ => countable_iUnion fun _ => (k _).property,?_⟩
  intro m c closed p u
  have e : Moore.Iteration.Skolem.Closed k m := by
    intro l b x r
    let s : List l.toFinset := l.attach.map fun y => ⟨y.val,List.mem_toFinset.mpr y.property⟩
    have a : s.map Subtype.val = l := by simp [s, Function.comp_def]
    exact closed l.toFinset (fun y k => b y (List.mem_toFinset.mp k))
      (mem_iUnion.mpr ⟨s,by rwa [a]⟩)
  obtain ⟨q,l,v⟩ := hk m c e p u
  refine ⟨q,l,?_⟩
  intro D n b r j
  obtain ⟨y,z,t,o⟩ := v D n (fun s => by
    obtain ⟨w,a,h⟩ := b s
    exact ⟨w,h,a⟩) r j
  exact ⟨y,t,z,o⟩

def restrictPlan (A : Set (Stage θ)) (p : Whole L) : Plan L A :=
  ⟨(paste A p (Plan.blank L univ)).val,(paste A p (Plan.blank L univ)).small,by
    intro i k
    by_contra h
    exact k (ite_eq_right h)⟩

theorem restrict_view (a : Lower A) (p : Whole L) (h : i ∈ A) :
    (restrictPlan A p).view i = p.view i :=
  (paste_agree _ _ (Plan.blank L univ)).view a h

theorem restrict_send (A : Set (Stage θ)) (p : Plan L A) : restrictPlan A p.send = p := by
  apply Plan.ext
  funext i
  by_cases h : i ∈ A
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (p.off h).symm

theorem restrict_iff (a : Lower A) :
    (W.order A).le (restrictPlan A p) (restrictPlan A q) ↔ Le W A p q := by
  constructor
  · intro h i k
    have e := h i k
    rwa [restrict_view a p k,restrict_view a q k] at e
  intro h i k
  rw [restrict_view a p k,restrict_view a q k]
  exact h _ k

theorem proper (v : Valid W B) (reg : Regular W B) (b : Lower B)
    (s : Often fun m : Set (Cell L) => ∀ i ∈ B, i ∈ Cell.times m →
      Add W (Cell.plans m) (Cell.groups m) i) :
    @Moore.PhiTree.Proper (Plan L B) (W.order B) := by
  let _ := W.order B
  let f := fun p : Plan L B => Cell.plan p.send
  let d := fun D : Set (Plan L B) => Cell.many (restrictPlan B ⁻¹' D)
  refine of_often f d (fun _ _ e => Plan.ext (congrArg (fun y : Whole L => y.val) (Cell.pi e))) ?_
  have cuts := (Often.include_one (Cell.span (L := L) B)).and (Often.include_one (Cell.span ∅))
  have closed := visit (Cell.pi (L := L)) fun y =>
    Often.include_one (Cell.plan (restrictPlan B y).send)
  refine ((Cell.closed W).and (cuts.and (s.and closed))).mono ?_
  rintro m ⟨c,⟨k,z⟩,step,e⟩ p hp
  obtain ⟨q,l,g⟩ := master c v reg b k z step (p := p.send) hp
  refine ⟨restrictPlan B q,by simpa only [restrict_send] using (restrict_iff b).mpr l,?_⟩
  intro D a dense r u
  have den : Dense W B (restrictPlan B ⁻¹' D) := by
    intro t
    obtain ⟨y,j,h⟩ := dense (restrictPlan B t)
    exact ⟨y.send,by change restrictPlan B y.send ∈ D; rwa [restrict_send],
      (restrict_iff b).mp (by rwa [restrict_send])⟩
  obtain ⟨y,n,j,t,w,o⟩ := g _ a den r.send ((restrict_iff b).mp (by rwa [restrict_send]))
  refine ⟨restrictPlan B y,e _ n,j,restrictPlan B t,?_,(restrict_iff b).mpr o⟩
  simpa only [restrict_send] using (restrict_iff b).mpr w

/-- The test for properness only concerns an individual named factor.
A fixed condition of the two-step order in the hull must admit a
master extension with any given master prefix below its projection. -/
def properLetter (i : Stage θ) (O : Preorder (Weak.P i)) (G : Weak.NameAt i O) :=
  let _ := O
  ∀ c : Mix.Coding G (Weak.labels θ i), Lift O c.order

theorem preserved {t : Weak.Tests θ}
    (h : ∀ i O G, t.proper i O G → properLetter i O G)
    {U : Run (Weak.labels θ)} (s : Safe (Weak.Allowed t) U B) (b : Lower B) :
    @Moore.PhiTree.Proper (Plan (Weak.labels θ) B) (U.order B) := by
  apply proper (fun j l => Weak.legal (s j l)) (regular s) b
  have l (i : Stage θ) :
      Often fun m : Set (Cell (Weak.labels θ)) =>
        i ∈ B → Add U (Cell.plans m) (Cell.groups m) i := by
    by_cases k : i ∈ B
    · obtain ⟨G,g,c,e⟩ := s i k
      have r : Lift (U.before i) (U i) := by rw [e]; exact h i _ G g c
      exact ((Cell.linked i).and (pull_rule (Cell.li i) r)).mono fun _ ⟨d,o⟩ _ =>
        adjoin c e d o
    exact Often.all fun _ _ u => (k u).elim
  exact (visit Cell.ti l).mono fun _ r i k m => r i m k

theorem preservation {t : Weak.Tests θ}
    (h : ∀ i O G, t.proper i O G → properLetter i O G) : Weak.Preservation t where
  prior _ i s := preserved h s (lower_io i)
  limit _ s := preserved h s (fun _ _ => subset_univ _)

def tests (action : ∀ i : Stage θ, ∀ O : Preorder (Weak.P i),
    Weak.NameAt i O → @Weak.Input (Weak.P i) O → Prop) : Weak.Tests θ :=
  ⟨properLetter,action⟩

theorem tests_preservation (action : ∀ i : Stage θ, ∀ O : Preorder (Weak.P i),
    Weak.NameAt i O → @Weak.Input (Weak.P i) O → Prop) : Weak.Preservation (tests action) :=
  preservation fun _ _ _ h => h

end
end PaperII.HighPath
