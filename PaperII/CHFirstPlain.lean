import PaperII.CHFirstHull

/-! # Total masters at the prefix and ordinary lifting -/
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

open Neutral.ListStep
open HighPath.Tag
variable {M : Set (World e)} {p r : P}

def Met (M : Set (World e)) (r : P) :=
  ∀ d, before d ∈ M → Prefix.Dense d →
    ∃ y : P, HighPath.Tag.past y ∈ M ∧ y ∈ d ∧ r ≤ y

theorem Met.down (k : Met M p) (l : r ≤ p) : Met M r := by
  intro d v w
  obtain ⟨x,t,g,k⟩ := k d v w
  exact ⟨x,t,g,l.trans k⟩

def chosen (M : Set (World e)) (r : P) :=
  {p : P | HighPath.Tag.past p ∈ M ∧ r ≤ p}

def Paired (M : Set (World e)) :=
  ∀ x y : P, HighPath.Tag.past x ∈ M → HighPath.Tag.past y ∈ M →
    before {p | p ≤ x ∧ p ≤ y ∨ ¬∃ q ≤ p, q ≤ x ∧ q ≤ y} ∈ M

theorem paired_often : Often (Paired (e := e)) := by
  have i : Function.Injective (HighPath.Tag.past (P := P) (Q := Fiber e)) :=
    fun _ _ l => HighPath.Tag.past.inj l
  exact (visit i fun x => visit i fun y => Often.include_one
    (before {p | p ≤ x ∧ p ≤ y ∨ ¬∃ q ≤ p, q ≤ x ∧ q ≤ y})).mono
      fun _ h x y a b => h x a y b

theorem Met.generic (k : Met M p) (a : Paired M) : Generic M (chosen M p) := by
  refine ⟨fun _ h => h.1,?_,?_,?_⟩
  · rintro x ⟨m,l⟩ y ⟨n,g⟩
    obtain ⟨v,h,b,w⟩ := k _ (a x y m n) (by
      intro r
      by_cases t : ∃ q ≤ r, q ≤ x ∧ q ≤ y
      · obtain ⟨q,j,i⟩ := t
        exact ⟨q,j,Or.inl i⟩
      exact ⟨r,le_rfl,Or.inr t⟩)
    exact ⟨v,⟨h,w⟩,b.resolve_right (not_not.mpr ⟨p,w,l,g⟩)⟩
  · exact fun _ u _ v g => ⟨v,u.2.trans g⟩
  intro d m b
  obtain ⟨q,h,u,v⟩ := k _ m b
  exact ⟨q,⟨h,v⟩,u⟩

def Raised (M : Set (World e)) (v : Fiber e) :=
  ∀ d, after d ∈ M → Prefix.Dense d → ∃ y, HighPath.Tag.next y ∈ M ∧ y ∈ d ∧ v ≤ y

theorem Raised.down {u v : Fiber e} (k : Raised M v) (l : u ≤ v) : Raised M u := by
  intro d w m
  obtain ⟨q,t,g,n⟩ := k _ w m
  exact ⟨q,t,g,l.trans n⟩

theorem strengthen (h : Total P) (c : M.Countable) (g : Towers.generic
    (inferInstance : Preorder P) M p) : ∃ r ≤ p, Met M r := by
  let T := {d : Set P | before d ∈ M ∧ Prefix.Dense d}
  have i : Function.Injective (before (P := P) (Q := Fiber e)) :=
    fun _ _ l => HighPath.Tag.before.inj l
  have : Countable T := ((c.preimage i).mono (show T ⊆ before ⁻¹' M from fun _ b => b.1)).to_subtype
  let H (d : T) := {q : P | ¬Compatible q p ∨
    ∃ z, HighPath.Tag.past z ∈ M ∧ z ∈ d.val ∧ q ≤ z}
  have many (d : T) : Prefix.Dense (H d) := by
    intro t
    by_cases j : Compatible t p
    · obtain ⟨r,x,y⟩ := j
      obtain ⟨z,a,b,u,k,l⟩ := g d.val d.property.1 (fun x => by
        obtain ⟨w,l,m⟩ := d.property.2 x
        exact ⟨w,m,l⟩) r y
      exact ⟨u,k.trans x,Or.inr ⟨z,a,b,l⟩⟩
    exact ⟨t,le_rfl,Or.inl j⟩
  obtain ⟨q,l,w⟩ := together h H many p
  refine ⟨q,l,?_⟩
  intro d m b
  obtain ⟨r,h,k⟩ := w ⟨d,m,b⟩
  obtain ⟨z,x,y,j⟩ := h.resolve_left (not_not.mpr ⟨q,k,l⟩)
  exact ⟨z,x,y,k.trans j⟩

variable {D : Input P} {K : Cuts a b c}
    {e' : Mix.Coding (D.task K).system E} (m' : Marks e')

def Plain (m : Marks e') (S : Set (World e')) :=
  Model m S ∧ Rich S ∧ Paired S ∧ Predict D m S ∧ Well a b (m.points S) ∧
    ∀ u, HighPath.Tag.next u ∈ S → HighPath.Tag.past u.base ∈ S

theorem plain_often (h : Total P) (sm : #P < Order.cof a.ToType) :
    Often (Plain m') := by
  have inj : Function.Injective (HighPath.Tag.next (P := P) (Q := Fiber e')) :=
    fun _ _ g => HighPath.Tag.next.inj g
  exact (model_often m' h sm).and (rich_often.and (paired_often.and
    ((predict_often m' D).and ((well_often m').and
      (visit inj fun u => Often.include_one (HighPath.Tag.past u.base))))))

variable {m'} {S : Set (World e')} {u : Fiber e'}

theorem Plain.one (A : Plain m' S) (h : Total P) (l : Met S p)
    (hu : HighPath.Tag.next u ∈ S) (x : p ≤ u.base) :
    ∃ r ≤ p, ∃ v ≤ u, v.base = r ∧ Raised S v := by
  obtain ⟨M,b0,y,k,w,g⟩ := A
  obtain ⟨r,i,d⟩ := Quad.dense a b _ D h M.small w p
  have c := Quad.read_lock a b _ D d
  have cap : Captures D a b (m'.points S) (fun q => q ≤ r) :=
    ⟨Unit,inferInstance,fun _ => Quad.decode a b _ (Quad.read a b _ D r),
      ⟨fun _ => c.1.1,fun _ => c.2.1.1,fun _ => c.2.2.1.1,fun _ => c.2.2.2.1⟩,
      fun _ n t h => ⟨t,le_rfl,(),c.down (h.trans n)⟩⟩
  obtain ⟨H,t,v,z,j⟩ := lift M b0 k (l.generic y) hu ⟨g u hu,x⟩ cap
  have bound := j r ⟨fun _ m => i.trans m.2,le_rfl⟩
  refine ⟨r,i,(r,z),bound _ v,rfl,?_⟩
  intro d s n
  obtain ⟨w,m,e⟩ := t.hits _ s n
  exact ⟨w,t.sub m,e,bound _ m⟩

theorem proper_lift [Nonempty P] (c : Mix.Coding (D.task K).system E)
    (h : Total P) (sm : #P < Order.cof a.ToType) :
    HighPath.Lift (inferInstance : Preorder P) c.order := by
  obtain ⟨m⟩ := marks_nonempty c
  refine (plain_often m h sm).mono ?_
  intro S b p g u n l
  let H (p : P) (v : Option E) :=
    (show Fiber c from (p,v)) ≤ u ∧ Raised S (p,v)
  have many (r : P) (q : r ≤ p) : ∃ t ≤ r, ∃ v, H t v := by
    obtain ⟨s,j,k⟩ := strengthen h b.1.count (HighPath.Generic.below g q)
    obtain ⟨w,i,⟨z,v⟩,t,rfl,a⟩ := b.one h k (u := u) n (j.trans (q.trans l))
    exact ⟨_,i.trans j,v,t,a⟩
  obtain ⟨v,w⟩ := HighPath.mix c p H (fun m k => ⟨le_trans m k.1,k.2.down m⟩) many
  refine ⟨v,⟨l,?_⟩,?_⟩
  · intro t j x y m o
    apply Value.regular
    intro z a
    obtain ⟨r,k,t,_⟩ := w z (a.trans j)
    exact ⟨r,k,t.2 _ le_rfl _ _ (Value.down _ (k.trans a) m) (Value.down _ (k.trans a) o)⟩
  intro d b k y a
  obtain ⟨r,l,_,f⟩ := w y.1 a.1
  obtain ⟨z,t,g,u⟩ := f _ b (fun x => by
    obtain ⟨y,l,j⟩ := k x
    exact ⟨y,j,l⟩)
  refine ⟨z,t,g,(r,y.2),c.law.same l _,?_⟩
  exact c.order.le_trans _ (r,v) _ ⟨le_rfl,fun _ k => a.2 _ (k.trans l)⟩ u

end
end PaperII.CHFirst
