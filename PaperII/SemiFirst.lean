import PaperII.SemiExpand
import PaperII.CHFirstResult

/-! # First-side labelled tests and expansion -/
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
open PaperII.CHFirst
variable (code : Whole L × Small ↪ Whole L)

theorem from_ordinary (W : Run L) :
    Often fun m => ∀ A p, ordinary W m A p → whole code W m A p := by
  have den := visit (graph_inj code) fun g =>
    Often.include_one (many (Prod.fst '' g))
  have ask := visit (graph_inj code) fun g => visit pi fun p =>
    select (value code) (fun x => (p,x) ∈ g)
  refine (den.and ask).mono ?_
  rintro m ⟨a,b⟩ A p h g y d r l
  obtain ⟨v,o,⟨⟨z,x⟩,k,e⟩,t,f,s⟩ := h _ (a g y) (by
    intro u
    obtain ⟨w,x,j,n⟩ := d u
    exact ⟨_,mem_image_of_mem Prod.fst n,j⟩) r l
  change z = v at e
  subst z
  obtain ⟨w,u,z⟩ := b _ y _ o ⟨x,k⟩
  exact ⟨v,w,z,u,t,f,s⟩

theorem label_dense (W : Run L) (m : Model L) (A) (p : Whole L)
    (h : ∀ v, Le W A v p → ∃ t, Le W A t v ∧ whole code W m A t) :
    whole code W m A p := by
  intro g m d r l
  obtain ⟨t,k,f⟩ := h r l
  obtain ⟨y,x,a,b,v,e,j⟩ := f g m d t (Le.self _ _ _)
  exact ⟨y,x,a,b,v,e.trans k,j⟩

def label_request {W : Run L} {A} (g : Label W A) : Set (Whole L × Small) :=
  {p | Stable W A g.val p.1 ∧
    ∀ x, g.val p.1 = value code x → p.2 = x}

theorem label_ready (g : Label W A) :
    ∀ p, ∃ y x, Le W A y p ∧ (y,x) ∈ label_request code g := by
  intro p
  obtain ⟨t,k,l⟩ := g.property p
  by_cases h : ∃ x, g.val t = value code x
  · obtain ⟨x,y⟩ := h
    exact ⟨t,x,l,k,fun _ e => value_inj code (y.symm.trans e)⟩
  exact ⟨t,(fun _ _ => Ordinal.ToType.mk ⟨0,Ordinal.omega_pos 1⟩),l,k,fun x e => (h ⟨x,e⟩).elim⟩

theorem respects (W : Run L) (c : Codes L) :
    Often (c.Respects W (whole code W)) := by
  have a := visit (si (L := L)) fun A => c.base W A
  have b := visit (si (L := L)) fun A => visit (c.inj W A) fun g =>
    Often.include_one (graph code (label_request code g))
  refine (a.and b).mono ?_
  rintro m ⟨u,v⟩ A ha t settled h B p f g y d r l
  obtain ⟨z,x,o,⟨w,k,e⟩,q,j,n⟩ := f _ (u _ ha t y) d r l
  obtain ⟨s,b,⟨a,mx⟩,m',i,lt,ls⟩ := h _ (v A ha w k) (label_ready code w)
    t (Le.self _ _ _)
  have eq := mx x ((a i ls).symm.trans ((settled _ k i lt).trans e))
  exact ⟨z,x,o,eq ▸ m',q,j,n⟩

theorem prior_fixed (l : Linked (plans m) (groups m) i (entries m i))
    (g : Fixed W m (Iio i) r) : Resolved (W.before i) (entries m i) (r.cut i) := by
  intro E k d
  obtain ⟨p,h,y,o⟩ := g _ (l.pull E k) (by
    intro t
    obtain ⟨q,b,v⟩ := d (t.cut i)
    exact ⟨q.send,by change q.send.cut i ∈ E; rwa [Plan.restore],of_cut (by rwa [Plan.restore])⟩)
  exact ⟨_,l.cut _ h,y,o.cut⟩

def downstream (i : Stage θ) (g : Set (Whole L × Small)) :=
  (fun p : Whole L × Small => (p.1.view i,p.2)) '' g

theorem transfer (W : Run L) (i : Stage θ) (v : Law (W.before i) (W i))
    (j : Small ↪ Option (L i)) (z : Option (L i) × Small ↪ Option (L i)) :
    Often fun m => ∀ p, Satisfies (W i) j z (entries m i) (p.view i) →
      whole code W m (Iic i) p := by
  have a := visit (graph_inj code) fun g =>
    Often.include_one (localCell i (coded z (downstream i g)))
  have inj : Function.Injective (fun x => localCell (L := L) i
      (Tag.after (output (P := Past L i) j x))) := by
    intro x y h
    exact output_inj j (Tag.after.inj (li i h))
  have b := visit inj fun x => Often.include_one (value code x)
  refine (a.and b).mono ?_
  rintro m ⟨d,e⟩ p f g y u r l
  obtain ⟨w,x,⟨⟨q,t⟩,m',eq⟩,z',k⟩ := f _ (d g y) (by
    intro a
    obtain ⟨o,rfl⟩ := view_onto a
    obtain ⟨w,b,c,s⟩ := u o
    exact ⟨w.view i,b,(at_step v).mp c,mem_image_of_mem _ s⟩)
  change (q.view i,t) = (w,x) at eq
  obtain ⟨s,h⟩ := Prod.mk.inj eq
  rw [← s] at k
  rw [← h] at z'
  exact ⟨q,t,m',e _ z',r,Le.self _ _ _,l.trans ((at_step v).mpr k)⟩

theorem Active.suffix {J : Type} [LinearOrder J] {M : J → Model L} {j : J}
    (h : Active ok K U M j) :
    Chain ok K (fun i : Ici j => M i.val) := by
  refine ⟨fun i => h.good i i.property,fun i => h.count i i.property,
    fun i l a => h.mono i l i.property a,?_⟩
  intro i k u a b
  have e : (fun t : Ici j => M t.val) '' Ico i k = M '' Ico i.val k.val := by
    ext
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.val,⟨m.1,m.2⟩,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,le_trans i.property m.1⟩,⟨m.1,m.2⟩,rfl⟩
  rw [e]
  exact h.before i k u i.property a b

theorem letter (c : Codes L) (v : Law (W.before i) (W i))
    {j : Small ↪ Option (L i)} {z : Option (L i) × Small ↪ Option (L i)}
    (s : SemiTower (W.before i) (W i) j z) : LetterOK W (whole code W) c i := by
  obtain ⟨o,k,h,t,g⟩ := s
  let f := fun m : Model L => entries m i
  have recs := c.visit_records (fun a m => k (f '' a) (f m))
    (fun a y => pull_rule (li i) (t _ (y.1.image f)))
  have good := ((pull_rule (li i) h).and recs).and ((linked i).and (transfer code W i v j z))
  refine ⟨_,good,?_⟩
  intro J _ _ _ M a U m p hp r l y
  let N := fun i : Ici a => M i.val
  have proj : Chain o k (f ∘ N) :=
    m.suffix.pull (fun _ _ x _ b => x b) (fun _ x => x.preimage (li i))
      (fun n => (m.good _ n.property).1.1) (fun n _ u => (m.good _ n.property).1.2 _ u)
  have eq : N ⊥ = M a := congrArg M (Ici.coe_bot a)
  have hit : Tag.next (p.view i) ∈ f (N ⊥) := by
    rw [eq]
    exact (m.good a le_rfl).2.1.view _ hp
  obtain ⟨u,w,b,n,s⟩ := g _ proj _ (fun n =>
    prior_fixed (m.good n n.property).2.1 (y _ n.property)) _ hit l.cut
  obtain ⟨q,d⟩ := view_onto (L := L) (i := i) (u,b)
  refine ⟨q,of_cut (by rw [show q.cut i = u from congrArg Prod.fst d]; exact w),
    q,fun _ _ => rfl,(at_step v).mpr (by rwa [d]),?_⟩
  rintro _ ⟨j,e,rfl⟩
  apply (m.good j e).2.2
  rw [d]
  exact s ⟨j,e⟩

variable {ρ : Neutral.Long.K} (σ : Source ρ Measurable)

def stagePlan (i : Stage ρ) : Whole (Aside.Labels σ) where
  val j := if j = i then some (Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr
    (Cardinal.aleph0_pos.trans (((σ.large _ (σ.line j).mc).aleph0_lt).trans
      (Cardinal.cantor _)))⟩) else none
  small := (countable_singleton i).mono fun _ k =>
    mem_singleton_iff.mpr (Classical.byContradiction fun n => k (ite_eq_right n))
  within := subset_univ _

theorem stage_inj : Function.Injective (stagePlan σ) := by
  intro i j e
  have y := congrArg (fun p : Whole (Aside.Labels σ) => p.val i) e
  by_contra k
  simp [stagePlan,k] at y

def alphabetCodes := Classical.choice (codes σ.inaccessible.aleph0_lt
  ⟨stagePlan σ,stage_inj σ⟩)

theorem first_inputs {W : Neutral.Long.Run (Aside.Labels σ)} {D : Set (Stage ρ)}
    (s : Safe (Aside.Allowed (tests σ)) W D)
    (h : ∀ A, Lower A → A ⊂ D → TotalAt W A) :
    Inputs W (whole (fullMark σ) W) D (alphabetCodes σ) := by
  refine ⟨fun i k => (s i k).2.1.1,?_,label_dense _ W,fun i k => (s i k).2.1.2.1,
    from_ordinary _ W,respects _ W _,h,fun i k =>
      letter _ _ (s i k).1 (s i k).2.1.2.2⟩
  intro m A p q g l
  exact whole_down _ g l

end Outer

end
end PaperII.Towers
