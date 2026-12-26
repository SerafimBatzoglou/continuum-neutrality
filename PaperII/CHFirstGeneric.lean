import PaperII.CHFirstWorld

/-! # Prefix filters meeting all internal challenges -/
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

abbrev Generic (S : Set (World e)) (G : Set P) :=
  Towers.Meets (inferInstance : Preorder P) (past ⁻¹' S) (before ⁻¹' S) G

theorem reflect {X : Type} (R : P → Prop) (down : ∀ {p q}, q ≤ p → R p → R q)
    (Z : P → X → Prop) (h : ∀ p, R p → ∃ q ≤ p, ∃ x, Z q x)
    (B : X → Set (World e) → Prop) (o : ∀ x, Often (B x)) :
    Often fun S : Set (World e) => ∀ G, Generic S G → (∃ p ∈ G, R p) →
      ∃ q ∈ G, ∃ x, Z q x ∧ B x S := by
  let D := {p | (∀ r ≤ p, ¬R r) ∨ ∃ x, Z p x}
  have d : Dense D := by
    intro p
    by_cases a : ∃ r ≤ p, R r
    · obtain ⟨r,l,m⟩ := a
      obtain ⟨q,g,t⟩ := h r m
      exact ⟨q,g.trans l,.inr t⟩
    exact ⟨p,le_rfl,.inl (fun r k m => a ⟨r,k,m⟩)⟩
  have v : Often fun S : Set (World e) => ∀ p, HighPath.Tag.past p ∈ S → (∃ x, Z p x) →
      ∃ x, Z p x ∧ B x S := by
    apply visit (fun _ _ l => HighPath.Tag.past.inj l)
    intro p
    by_cases g : ∃ x, Z p x
    · obtain ⟨x,a⟩ := g
      exact (o x).mono fun _ b _ => ⟨x,a,b⟩
    exact Often.all fun _ _ k => (g k).elim
  refine ((Often.include_one (before D)).and v).mono ?_
  rintro S ⟨m,k⟩ G y ⟨p,l,u⟩
  obtain ⟨q,n,w⟩ := y.hits _ m d
  obtain ⟨r,_,g,t⟩ := y.directed _ l _ n
  exact ⟨q,n,k q (y.sub n) (w.resolve_left (fun z => z r t (down g u)))⟩

theorem reflect_all {X : Type} (Z : P → X → Prop) (h : ∀ p, ∃ q ≤ p, ∃ x, Z q x)
    (B : X → Set (World e) → Prop) (o : ∀ x, Often (B x)) :
    Often fun S : Set (World e) => ∀ G, Generic S G → G.Nonempty →
      ∃ q ∈ G, ∃ x, Z q x ∧ B x S :=
  (reflect (fun _ => True) (fun _ _ => trivial) Z (fun p _ => h p) B o).mono
    fun _ a G g ⟨p,l⟩ => a G g ⟨p,l,trivial⟩

namespace Marks
variable (K : Game.Cuts a b c) (R : Requests P c.ToType) (L : Limits a.ToType b.ToType c.ToType)

def live (G : Set P) (ν : I) (n : ℕ) (s : State a b c) :=
  ∃ p ∈ G, win (pay K R ν) s n p

theorem starts_at (st : Starts K R) :
    Often fun S => ∀ i ∈ (K.dom (points m S)).mu, ∀ G, Generic S G → G.Nonempty →
      ∃ ν ∈ (K.dom (points m S)).mu, i < ν ∧ ∀ n, live K R G ν n initial := by
  apply visit_mu
  intro i
  have h := reflect_all (fun p ν => i < ν ∧ ∀ n, win (pay K R ν) initial n p) (st i)
    (fun ν S => ν ∈ (K.dom (points m S)).mu) (fun ν => Often.include_one (m (up K.mu.le ν)))
  refine h.mono ?_
  intro S a G g k
  obtain ⟨q,n,ν,⟨l,h⟩,v⟩ := a G g k
  exact ⟨ν,v,l,fun n' => ⟨q,n,h n'⟩⟩

theorem has (l : Points a b c) : Often fun S => (K.dom (points m S)).Has l :=
  (include_points m (K.coords_fin l).countable).mono fun _ h => K.coords_iff.mp h

theorem steps_at (bnd : Bounded (pay K R) L) :
    Often fun S => ∀ s, (K.dom (points m S)).Built s →
      ∀ l, (K.dom (points m S)).Has l → (K.dom (points m S)).Has (L.bound s l) ∧
      ∀ ν ∈ (K.dom (points m S)).mu, ∀ n : ℕ,
        ∀ G, Generic S G → live K R G ν (n+1) s →
        ∃ p e', (K.dom (points m S)).Has p ∧ (K.dom (points m S)).Has e' ∧
          l ≤ p ∧ Below p e' ∧ e' ≤ L.bound s l ∧ live K R G ν n (play s l p e') := by
  apply visit_state
  intro s
  apply visit_tuple
  intro l
  apply (has m K (L.bound s l)).and
  apply visit_mu
  intro ν
  apply Often.count
  intro n
  have h := reflect (X := Points a b c × Points a b c) (win (pay K R ν) s (n+1)) (fun l g => down (pay_down K R ν) g l)
    (fun p y => Respond (pay K R) L ν n s l y.1 y.2 p)
    (fun p g => by
      obtain ⟨q,k,x,w,d⟩ := bnd ν n s l p g
      exact ⟨q,k,(x,w),d⟩)
    (fun y S => (K.dom (points m S)).Has y.1 ∧ (K.dom (points m S)).Has y.2)
    (fun y => (has m K y.1).and (has m K y.2))
  refine h.mono ?_
  intro S a G g k
  obtain ⟨q,n,⟨x,w⟩,⟨lx,xw,wb,u⟩,mx,mw⟩ := a G g k
  exact ⟨x,w,mx,mw,lx,xw,wb,q,n,u⟩

theorem inside (st : Starts K R) (bnd : Bounded (pay K R) L) :
    Often fun S => ∀ G, Generic S G → G.Nonempty →
      Inside L (K.dom (points m S)) (live K R G) := by
  let i : I := ToType.mk ⟨0,omega_pos 1⟩
  let l : Points a b c := (Classical.choice (large_nonempty K.sizes.a),
    Classical.choice (large_nonempty K.sizes.largeB),Classical.choice (large_nonempty K.sizes.largeC))
  refine ((Often.include_one (m (up K.mu.le i))).and ((has m K l).and
    ((starts_at m K R st).and (steps_at m K R L bnd)))).mono ?_
  rintro S ⟨b,h,s,k⟩ G g n
  exact ⟨⟨i,b⟩,⟨l,h⟩,fun hs x hx => (k _ hs _ hx).1,
    fun i u => s _ u G g n, fun v hs p x hx => (k _ hs _ hx).2 _ v _ G g p⟩

end Marks

end
end PaperII.CHFirst
