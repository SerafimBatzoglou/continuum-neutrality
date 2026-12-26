import PaperII.CHFirstMove

/-! # Simultaneous internal availability of finite guards -/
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

open Neutral.ListStep Neutral.Compact
open HighPath.Tag

structure Model (m : Marks e) (S : Set (World e)) : Prop where
  count : S.Countable
  all : after Set.univ ∈ S
  point : (m.points S).Nonempty
  ini : InitialMu (m.points S)
  sub : ∀ x, Known S x → x.stem.node x.stem.top ⊆ m.points S
  start : ∀ u : Fiber e, HighPath.Tag.next u ∈ S → ∀ G, Generic S G → u.base ∈ G →
    ∃ x, Known S x ∧ x.base ∈ G ∧ x.pack e ≤ u
  play : ∀ z : Request e, Known S z.step → z.point ∈ m.points S → after z.dense ∈ S →
    z.Can m S ∧ z.Picked m S

theorem starts_often (u : Fiber e) :
    Often fun S : Set (World e) => ∀ G, Generic S G → u.base ∈ G →
      ∃ x, Known S x ∧ x.base ∈ G ∧ x.pack e ≤ u := by
  have h := reflect (fun p => p ≤ u.base) (fun a b => a.trans b)
    (fun p x => x.base = p ∧ Step.pack e x ≤ u) (fun p k => by
      obtain ⟨x,l⟩ := Step.below e (u.shift p)
      exact ⟨x.base,Fiber.base_le l,x,rfl,l.trans (Fiber.shift_le k)⟩)
    (fun x S => Known S x) (fun x => Often.include_one (HighPath.Tag.next (x.pack e)))
  refine h.mono ?_
  intro S z G g f
  obtain ⟨p,l,x,⟨rfl,b⟩,k⟩ := z G g ⟨u.base,f,le_rfl⟩
  exact ⟨x,k,l,b⟩

theorem initial_often : Often fun S => InitialMu (m.points S) := by
  have h := Marks.visit_mu m T.cuts.toCuts fun i =>
    Marks.include_points m ((Branches.initial_countable i).image (up T.cuts.mu.le))
  have k := Often.all (P := fun S : Set (World e) => S.Countable) fun _ c => c
  exact (k.and h).mono fun _ ⟨c,a⟩ =>
    initial_of_down T.cuts.mu.le (c.preimage m.injective) fun i j x y =>
      a i x (mem_image_of_mem _ (show j ∈ Iio i from y))

theorem model_often (h : Total P) (sm : #P < Order.cof a.ToType) : Often (Model m) := by
  have cnt := Often.all (P := fun S : Set (World e) => S.Countable) fun _ c => c
  have all := Often.include_one (after (P := P) (Set.univ : Set (Fiber e)))
  let x := Classical.choice (large_nonempty T.cuts.sizes.largeC)
  have pt := Often.include_one (m x)
  have sub := visit_step (e := e) fun s =>
    Marks.include_points m (s.stem.good _ le_rfl).small
  have start := visit (show Function.Injective (HighPath.Tag.next (P := P) (Q := Fiber e))
    from fun _ _ l => HighPath.Tag.next.inj l) (starts_often (e := e))
  have play : Often fun S : Set (World e) => ∀ z : Request e, Known S z.step →
      z.point ∈ m.points S → after z.dense ∈ S → z.Can m S ∧ z.Picked m S := by
    let R (x : Step T) (ξ : c.ToType) (d : Set (Fiber e)) (S : Set (World e)) :=
      ∀ g : Prefix.Dense d, Request.Can m ⟨x,ξ,d,g⟩ S ∧ Request.Picked m ⟨x,ξ,d,g⟩ S
    have r (x ξ d) (g : Prefix.Dense d) : Often (R x ξ d) := by
      let z : Request e := ⟨x,ξ,d,g⟩
      exact ((z.playable m h sm).and (z.reflects m)).mono fun _ b _ => b
    exact (visit_step (e := e) fun x => Marks.visit_points m fun ξ =>
      visit_ask (r x ξ)).mono fun _ a z k t v => a _ k _ t _ v z.many z.many
  refine (cnt.and (all.and (pt.and ((initial_often m).and
    (sub.and (start.and play)))))).mono ?_
  rintro S ⟨c,b,g,i,s,a,w⟩
  exact ⟨c,b,⟨x,g⟩,i,s,a,w⟩

namespace Model
variable {m} {S : Set (World e)} (M : Model m S)

include M in
theorem small : (m.points S).Countable := M.count.preimage m.injective

def asks (S : Set (World e)) := {D : Set (Fiber e) | after D ∈ S ∧ Prefix.Dense D}

include M in
theorem listing : ∃ d : ℕ → Set (Fiber e), asks S = range d := by
  have inj : Function.Injective (after (P := P) (Q := Fiber e)) :=
    fun _ _ l => HighPath.Tag.after.inj l
  have c : (asks S).Countable := (M.count.preimage inj).mono fun _ h => h.1
  exact c.exists_eq_range ⟨Set.univ,M.all,fun p => ⟨p,le_rfl,mem_univ _⟩⟩

end Model

end
end PaperII.CHFirst
