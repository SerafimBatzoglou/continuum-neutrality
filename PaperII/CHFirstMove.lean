import PaperII.CHFirstGeneric

/-! # One internal dense extension with finitely many ladder tests -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

abbrev Known (S : Set (World e)) (x : Step T) := HighPath.Tag.next (x.pack e) ∈ S

theorem visit_step {R : Step T → Set (World e) → Prop} (h : ∀ x, Often (R x)) :
    Often fun S : Set (World e) => ∀ x, Known S x → R x S :=
  visit ((show Function.Injective (HighPath.Tag.next (P := P) (Q := Fiber e))
    from fun _ _ l => HighPath.Tag.next.inj l).comp (Step.packed e)) h

theorem visit_ask {R : Set (Fiber e) → Set (World e) → Prop}
    (h : ∀ D, ListStep.Prefix.Dense D → Often (R D)) :
    Often fun S : Set (World e) => ∀ D, after D ∈ S → ListStep.Prefix.Dense D → R D S := by
  apply visit (fun _ _ l => HighPath.Tag.after.inj l)
  intro D
  by_cases b : ListStep.Prefix.Dense D
  · exact (h D b).mono fun _ a _ => a
  exact Often.all fun _ _ d => (b d).elim

theorem visit_finite {R : Finset c.ToType → Set (World e) → Prop} (h : ∀ u, Often (R u)) :
    Often fun S => ∀ u : Finset c.ToType, ↑u ⊆ Marks.points m S → R u S := by
  apply Often.finite (fun S => {u : Finset c.ToType | ↑u ⊆ Marks.points m S}) _ _ h
  · intro S cnt
    have k := cnt.preimage m.injective
    have : Countable (Marks.points m S) := k.to_subtype
    apply (countable_range (fun s : Finset (Marks.points m S) => s.image Subtype.val)).mono
    intro u a
    exact ⟨u.attach.image (fun x => (⟨x.val,a x.property⟩ : Marks.points m S)),by
      ext; simp; exact fun h => a h⟩
  intro S u a
  exact ⟨m '' (↑u : Set c.ToType),image_subset_iff.mpr a,u.finite_toSet.image _,
    fun _ k => mem_image_of_mem _ k⟩

namespace Request
variable (z : Request e)

def kept (S : Set (World e)) : Reply e → Prop
  | none => True
  | some (v,y) => HighPath.Tag.next v ∈ S ∧ Known S y ∧ HighPath.Tag.past y.base ∈ S

def Picked (m : Marks e) (z : Request e) (S : Set (World e)) :=
  ∀ t : Finset c.ToType, ↑t ⊆ Marks.points m S → ∀ G, Generic S G → G.Nonempty →
    ∃ p ∈ G, ∃ v, (z.decide t).pick p v ∧ kept S v

theorem reflects : Often (Picked m z) := by
  apply visit_finite
  intro t
  apply reflect_all _ (z.decide t).full
  rintro (_|⟨v,y⟩)
  · exact Often.all fun _ _ => trivial
  exact (Often.include_one (HighPath.Tag.next v)).and
    ((Often.include_one (HighPath.Tag.next (y.pack e))).and
      (Often.include_one (HighPath.Tag.past y.base)))

def Can (m : Marks e) (z : Request e) (S : Set (World e)) :=
  ∃ L, ∀ G, Generic S G → G.Nonempty →
    Inside L (T.cuts.dom (Marks.points m S)) (Marks.live T.cuts.toCuts z.result G)

theorem playable (h : Total P) (sm : #P < Order.cof a.ToType) : Often (Can m z) := by
  obtain ⟨L,b⟩ := z.bounds sm
  exact (Marks.inside m _ _ _ (z.begins h sm) b).mono fun _ k => ⟨L,k⟩

structure Hit (S : Set (World e)) (G : Set P) (y : Step T) : Prop where
  known : Known S y
  base : y.base ∈ G
  below : y.pack e ≤ z.step.pack e
  witness : ∃ v ∈ z.dense, HighPath.Tag.next v ∈ S ∧ y.pack e ≤ v
  grow : Step.New z.step.stem y.stem {z.point}

variable {m} {z} {S : Set (World e)} {G : Set P}

theorem move (z : Request e)
    (h : Can m z S) (k : Picked m z S) (g : Generic S G) (u : z.step.base ∈ G)
    {r : P} (lb : ∀ p ∈ G, r ≤ p)
    (cnt : (Marks.points m S).Countable) (ini : InitialMu (Marks.points m S))
    (sub : ∀ w : Step T, Known S w → w.stem.node w.stem.top ⊆ Marks.points m S)
    {ι : Type} [Finite ι] {D : ι → LadderTable}
    (hl : Game.Cuts.Ladders a b (Marks.points m S) D) (target : Word) :
    ∃ y, z.Hit S G y ∧ ∀ i, z.step.stem.top < i → i ≤ y.stem.top →
      ∀ j, ACode.Pass (D j) a b (y.stem.node i) (Marks.points m S) target := by
  obtain ⟨L,w⟩ := h
  obtain ⟨l,a⟩ := Forced.above T.cuts.toCuts cnt
  have ne : G.Nonempty := ⟨_,u⟩
  have finish : ∀ ν ∈ (T.cuts.dom (Marks.points m S)).mu, ∀ s,
      (T.cuts.dom (Marks.points m S)).Built s → Marks.live T.cuts.toCuts z.result G ν 1 s →
        ∃ q ∈ Iic r, ∃ p e', pay T.cuts.toCuts z.result ν (play s l p e') q := by
    rintro ν _ s _ ⟨p,hp,n⟩
    obtain ⟨q,g,x,o,_,_,u⟩ := n l.1 r (lb _ hp)
    obtain ⟨v,h,y,d,_,_,m⟩ := u l.2.1 q le_rfl
    obtain ⟨t,f,z,c,_,_,k⟩ := m l.2.2 v le_rfl
    exact ⟨t,f.trans (h.trans g),(x,y,z),(o,d,c),k⟩
  obtain ⟨q,lq,t,mt,pass⟩ := Reverse.guards T.cuts.toCuts z.result ini hl (w G g ne) a finish target
  obtain ⟨p,hp,v,d,kv⟩ := k t mt G g ne
  have ok := (z.choice_good t).choose_spec _ _ d
  rcases v with _|⟨v,y⟩
  · exact (ok ⟨r,lb _ hp,lb _ u⟩).elim
  obtain ⟨m',h,yb⟩ := kv
  obtain ⟨f,j,x,n,o⟩ := ok
  refine ⟨y,⟨h,g.up _ hp _ yb n,j.trans x,⟨v,f,m',j⟩,o.1,
    fun i l s w hw => o.2 _ l s (by rw [mem_singleton_iff.mp hw]; exact mem_insert _ _)⟩,?_⟩
  intro i e' a'
  have s := y.stem.sub a' le_rfl
  exact pass q le_rfl _ (y.stem.good i a').initial (s.trans (sub y h))
    ((subset_insert _ _).trans (o.2 _ e' a')) (fun _ m =>
      ⟨v,y,(z.decide t).down (le_trans lq (lb p hp)) d,s m⟩)

end Request

end
end PaperII.CHFirst
