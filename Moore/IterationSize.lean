import Moore.Master
import Continuum.IterationCodes

/-!
# A small preorder presenting each stage

Large ambient universes are allowed for the ordinal trace presentation.
The labels can be drawn from a fixed alphabet of cardinality τ, with
a fresh interpretation of that alphabet at each stage. We bound the
number of records independently of the interpretation. This avoids
assuming an enumeration of all names before the prefixes are built.
-/

namespace Moore.Iteration
open Moore.Traces Set Cardinal
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ τ : Cardinal.{0}} {α β : O}

/-- A small family covering specified large-universe objects. -/
def Lists (τ : Cardinal.{0}) {X : Type*} (s : Set X) : Prop :=
  ∃ C : Type, #C ≤ τ ∧ ∃ f : C → X, s ⊆ range f

namespace Lists
variable {X Y : Type*} {s : Set X} {t : Set Y}

theorem smaller (h : Lists τ s) {r : Set X} (le : r ⊆ s) : Lists τ r := by
  obtain ⟨C,hc,f,hf⟩ := h
  exact ⟨C,hc,f,le.trans hf⟩

theorem induced (h : Lists τ s) (f : Y → X) (inj : InjOn f t) (sub : MapsTo f t s) :
    Lists τ t := by
  obtain ⟨C,hc,g,hg⟩ := h
  let D := {i : C // ∃ y ∈ t, f y = g i}
  choose k hk eq using fun i : D => i.property
  refine ⟨D,(mk_subtype_le _).trans hc,k,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := hg (sub hy)
  let j : D := ⟨i,y,hy,hi.symm⟩
  exact ⟨j,inj (hk j) hy ((eq j).trans hi)⟩

theorem pair (inf : ℵ₀ ≤ τ) (h : Lists τ s) (k : Lists τ t) : Lists τ (s ×ˢ t) := by
  obtain ⟨C,hc,f,hf⟩ := h
  obtain ⟨D,hd,g,hg⟩ := k
  refine ⟨C × D,prod inf hc hd,Prod.map f g,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨i,rfl⟩ := hf hx
  obtain ⟨j,rfl⟩ := hg hy
  exact ⟨(i,j),rfl⟩

def opt (s : Set X) : Set (Option X) := {p | ∀ x, p = some x → x ∈ s}

theorem optional (inf : ℵ₀ ≤ τ) (h : Lists τ s) : Lists τ (opt s) := by
  obtain ⟨C,hc,f,hf⟩ := h
  refine ⟨Option C,option inf hc,Option.map f,?_⟩
  rintro (_|x) hx
  · exact ⟨none,rfl⟩
  obtain ⟨i,rfl⟩ := hf (hx x rfl)
  exact ⟨some i,rfl⟩

theorem finite (inf : ℵ₀ ≤ τ) (h : Lists τ s) : Lists τ {e : Finset X | ↑e ⊆ s} := by
  obtain ⟨C,hc,f,hf⟩ := h
  refine ⟨Finset C, (mk_le_of_surjective List.toFinset_surjective).trans
      ((mk_list_le_max _).trans (max_le inf hc)),fun d => d.image f,?_⟩
  intro e he
  choose g hg using fun i : e => hf (he i.property)
  refine ⟨e.attach.image g,?_⟩
  simp only [Finset.image_image,Function.comp_def]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hg i).symm ▸ i.property
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,hg _⟩

def parts (s : Set X) := {e : Set X | e.Finite ∧ e ⊆ s}

theorem finite_sets (inf : ℵ₀ ≤ τ) (h : Lists τ s) : Lists τ (parts s) := by
  obtain ⟨C,hc,f,hf⟩ := h.finite inf
  refine ⟨C,hc,fun i => (f i : Set X),?_⟩
  intro e he
  obtain ⟨i,hi⟩ := hf (show (↑he.1.toFinset : Set X) ⊆ s by simpa using he.2)
  exact ⟨i,by simp [hi]⟩

def smallParts (s : Set X) := {e : Set X | e.Countable ∧ e ⊆ s}

theorem countable_sets (inf : ℵ₀ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ)
    (h : Lists τ s) : Lists τ (smallParts s) := by
  obtain ⟨C,hc,f,hf⟩ := h
  refine ⟨{t : Set C // #t ≤ ℵ₀},(mk_bounded_set_le _ _).trans
    ((power_le_power_right (max_le hc inf)).trans pow),fun t => f '' t.val,?_⟩
  intro e he
  choose g hg using fun x : e => hf (he.2 x.property)
  have _ := he.1.to_subtype
  refine ⟨⟨range g,le_aleph0_iff_set_countable.mpr (countable_range g)⟩,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact (hg i).symm ▸ i.property
  · intro hx
    exact ⟨g ⟨x,hx⟩,mem_range_self _,hg _⟩

end Lists

variable (F : Language A L W B)

def Space (θ : Cardinal.{0}) := {x | ∃ k < θ.ord, x ∈ F.H k}

theorem space_bound (inf : ℵ₀ ≤ τ) (le : θ ≤ τ)
    (levels : ∀ k < θ.ord, Lists τ (F.H k)) : Lists τ (Space F θ) := by
  let level := fun i : Index θ => i.toOrd.val
  choose C hc f hf using fun i : Index θ => levels (level i) i.toOrd.property
  refine ⟨Σ i, C i,?_,fun t => f t.1 t.2,?_⟩
  · rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => τ) hc).trans
    rw [sum_const,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' le le_rfl).trans_eq (mul_eq_self inf)
  · rintro x ⟨k,hk,hx⟩
    let i : Index θ := Ordinal.ToType.mk ⟨k,hk⟩
    have e : level i = k := by simp [level,i,Ordinal.ToType.toOrd]
    obtain ⟨j,hj⟩ := hf i (e.symm ▸ hx)
    exact ⟨⟨i,j⟩,hj⟩

theorem levels_of_small (le : θ ≤ τ)
    (levels : ∀ k < θ.ord, ∃ a < θ, SmallLevel F k a) :
    ∀ k < θ.ord, Lists τ (F.H k) := by
  intro k hk
  obtain ⟨a,ha,_,_,_,V,listH,cover,size⟩ := levels k hk
  have le' : #V ≤ #V ^ ℵ₀ := self_le_power _ one_lt_aleph0.le
  exact ⟨V,le'.trans (size.trans ha).le |>.trans le,listH,cover⟩

theorem index_list (le : θ ≤ τ) : Lists τ (Iio θ.ord) := by
  refine ⟨Index θ,(mk_ord_toType _).le.trans le,fun i => i.toOrd.val,?_⟩
  intro k hk
  exact ⟨Ordinal.ToType.mk ⟨k,hk⟩,by simp [Ordinal.ToType.toOrd]⟩

/-- Needed to inspect the finite labels of a good condition. A ground
forcing presentation can use any world realizing the prefix, since the
anchor and threshold inequalities do not depend on the world. -/
structure ShapeBounds (θ : Cardinal.{0}) : Prop where
  height : ∀ k < θ.ord, ∀ x, F.shape k x → F.height x < θ.ord
  witness : ∀ p, Good F θ.ord p → ∀ k < θ.ord, p.data k ≠ blank → ∃ w, F.admits k w p

def EntrySpace (θ : Cardinal.{0}) : Set (Entry A L) :=
  let X := Lists.smallParts (Space F θ)
  {d | d.dec ⊆ Lists.opt X ×ˢ Space F θ ∧
       d.tests ⊆ X ×ˢ Iio θ.ord ×ˢ (Set.univ : Set L)}

theorem entry_bound (inf : ℵ₀ ≤ τ) (le : θ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ)
    (items : Lists τ (Space F θ)) (labels : Lists τ (Set.univ : Set L)) :
    Lists τ (EntrySpace F θ) := by
  have X := items.countable_sets inf pow
  have d := ((X.optional inf).pair inf items).finite_sets inf
  have t := (X.pair inf ((index_list le).pair inf labels)).finite_sets inf
  have h := d.pair inf (t.pair inf (labels.optional inf))
  apply h.induced (fun e => (e.dec,e.tests,e.block))
  · rintro ⟨_,_,_,_,_⟩ _ ⟨_,_,_,_,_⟩ _ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    rfl
  · intro e he
    exact ⟨⟨e.finiteDec,he.1⟩,⟨e.finiteTests,he.2⟩,fun _ _ => mem_univ _⟩

theorem entry_mem (shape : ShapeBounds F θ) {p : Plan A L} (hp : Good F θ.ord p)
    {k : O} (hk : k < θ.ord) (ne : p.data k ≠ blank) : p.data k ∈ EntrySpace F θ := by
  obtain ⟨w,hw⟩ := shape.witness _ hp k hk ne
  have check := (hp.valid k hk.le w hw).2
  have node (x) (hx : x ∈ F.nodes p.gens k) :
      x ∈ Lists.smallParts (Space F θ) ∧ F.height x < θ.ord := by
    obtain ⟨g,hg,ha,rfl⟩ := hx
    obtain ⟨cnt,_,_,_,legal⟩ := hp.gen g hg
    exact ⟨⟨cnt.mono inter_subset_left,fun _ h => ⟨k,hk,h.2⟩⟩,shape.height _ hk _ (legal _ ha)⟩
  constructor
  · rintro ⟨x,a⟩ h
    refine ⟨?_,k,hk,(hp.typed k).1 x a h⟩
    rintro y hy
    change x = some y at hy
    subst x
    exact (node _ (check.anchored h)).1
  · rintro ⟨y,t,l⟩ h
    have cin : (y,t,F.read k w l y) ∈ (evalAt F k w (p.data k)).tests := ⟨_,h,rfl⟩
    obtain ⟨hy,ht⟩ := check.tested cin
    exact ⟨(node _ hy).1,ht.trans (node _ hy).2,mem_univ _⟩


def finiteData (p : Plan A L) : Set (O × Entry A L) :=
  {z | p.data z.1 ≠ blank ∧ p.data z.1 = z.2}

theorem data_inj {p q : Plan A L} (h : finiteData p = finiteData q) :
    p.data = q.data := by
  funext k
  by_cases hp : p.data k = blank
  · by_cases hq : q.data k = blank
    · exact hp.trans hq.symm
    have m : (k,q.data k) ∈ finiteData p := h.ge ⟨hq,rfl⟩
    exact m.2
  have m : (k,p.data k) ∈ finiteData q := h.le ⟨hp,rfl⟩
  exact m.2.symm

theorem data_fin {p : Plan A L} (hp : Good F α p) : (finiteData p).Finite := by
  obtain ⟨s,_,off⟩ := hp.data
  apply (s.finite_toSet.image (fun k => (k,p.data k))).subset
  rintro ⟨k,d⟩ ⟨h,eq⟩
  exact ⟨k,by_contra fun h' => h (off k h'),Prod.ext rfl eq⟩

/-- Simultaneous size bound for all prefixes through θ. The same space
of finite records works regardless of the names assigned to labels. -/
theorem plan_bound (reg : θ.IsRegular) (lt : ℵ₀ < θ) (le : θ ≤ τ)
    (pow : τ ^ ℵ₀ ≤ τ) (shape : ShapeBounds F θ)
    (levels : ∀ k < θ.ord, Lists τ (F.H k)) (labels : Lists τ (Set.univ : Set L))
    (ha : α ≤ θ.ord) : Lists τ {p | Good F α p} := by
  have inf := lt.le.trans le
  have items := space_bound F inf le levels
  have codes := (index_list le).pair inf (items.countable_sets inf pow)
  have g : Lists τ {g : Gen A | g.top < θ.ord ∧ g.body ∈ Lists.smallParts (Space F θ)} := by
    apply codes.induced (fun g => (g.top,g.body))
    · rintro ⟨_,_⟩ _ ⟨_,_⟩ _ e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    exact fun _ h => h
  have ents := ((index_list le).pair inf (entry_bound F inf le pow items labels)).finite_sets inf
  apply ((g.finite inf).pair inf ents).induced (fun p => (p.gens,finiteData p))
  · intro p _ q _ e
    obtain ⟨he,hd⟩ := Prod.mk.inj e
    have h := data_inj hd
    cases p; cases q
    simp only at he h
    rw [he,h]
  · intro p hp
    have good := include_prefix F ha hp
    refine ⟨?_,data_fin F good,?_⟩
    · intro g hg
      obtain ⟨cnt,hk,act,sub,_⟩ := good.gen g hg
      have h : g.top < θ.ord := hk.lt_of_ne (fun e => not_active_top F reg lt cnt (e ▸ act.2))
      exact ⟨h,cnt,fun _ hx => ⟨_,h,sub hx⟩⟩
    · rintro ⟨k,d⟩ ⟨ne,e⟩
      change p.data k = d at e
      subst d
      have hk : k < θ.ord := by
        rcases lt_trichotomy k θ.ord with h|h|h
        · exact h
        · subst k; exact False.elim (no_top F reg lt good (Or.inr ne))
        exact False.elim (ne (above_empty F good h).2)
      exact ⟨hk,entry_mem F shape good hk ne⟩

/-- Records, indexed in the small universe. Equivalent records may
share exactly the same extensions. -/
structure Presentation (α : O) where
  persistent : Persistent F
  carrier : Type
  read : carrier → Plan A L
  good : ∀ x, Good F α (read x)
  onto : ∀ p, Good F α p → ∃ x, read x = p

structure Cond (R : Presentation F α) where
  val : R.carrier

variable {F}

def Cond.plan {R : Presentation F α} (x : Cond F R) := R.read x.val

instance {R : Presentation F α} : Preorder (Cond F R) where
  le x y := Through F α x.plan y.plan
  le_refl _ := through_self F _ _
  le_trans _ _ _ := through_trans F R.persistent

theorem Cond.good {R : Presentation F α} (x : Cond F R) : Good F α x.plan := R.good x.val

theorem Presentation.cover (R : Presentation F α) {p} (hp : Good F α p) :
    ∃ x : Cond F R, x.plan = p := by
  obtain ⟨x,hx⟩ := R.onto _ hp
  exact ⟨⟨x⟩,hx⟩

instance (R : Presentation F α) : Nonempty (Cond F R) :=
  (R.cover (empty_good F α)).nonempty

theorem present (hF : Persistent F) (h : Lists τ {p | Good F α p}) :
    ∃ R : Presentation F α, #(Cond F R) ≤ τ := by
  obtain ⟨C,hc,f,hf⟩ := h
  let R : Presentation F α := {
    persistent := hF
    carrier := {x : C // Good F α (f x)}
    read x := f x.val
    good x := x.property
    onto p hp := by
      obtain ⟨x,rfl⟩ := hf hp
      exact ⟨⟨x,hp⟩,rfl⟩ }
  refine ⟨R,?_⟩
  let m : Cond F R → C := fun x => x.val.val
  have inj : Function.Injective m := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg Cond.mk (Subtype.ext h)
  exact (mk_le_of_injective inj).trans hc

theorem compatible_iff {R : Presentation F α} {p q : Cond F R} :
    Continuum.Compatible p q ↔ Compatible F α p.plan q.plan := by
  constructor
  · rintro ⟨v,hp,hq⟩
    exact ⟨v.plan,v.good,hp,hq⟩
  · rintro ⟨v,hv,hp,hq⟩
    obtain ⟨r,rfl⟩ := R.cover hv
    exact ⟨r,hp,hq⟩

theorem Presentation.chain (R : Presentation F α) (cc : CC F α θ) :
    Continuum.ChainCondition θ (Cond F R) := by
  intro f
  obtain ⟨x,y,ne,comp⟩ := cc (Index θ) (mk_ord_toType θ).ge
    (fun i => (f i).plan) (fun i => (f i).good)
  exact ⟨x,y,ne,compatible_iff.mpr comp⟩

end
end Moore.Iteration



