import PaperII.CHFirstFiber
import PaperII.CHFirstRounds

/-! # Pure steps and requests to a dense set

An answer to a finite set of stamps includes every new node between
the given stem and the answer. The answer itself is chosen coherently
on a dense open part of the prefix order.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)

structure Step (T : Task P a b c) where
  base : P
  stem : Stem a b c
  ok : (T.active (some stem)).atCond base

namespace Step

def letter (s : Stem a b c) := (e.full (Mix.Name.pure (some s))).choose

def pack (x : Step T) : Fiber e := (x.base,letter e x.stem)

theorem pick_iff (x : Step T) (p : P) (z : Label a b c) :
    (pack e x).selects p z ↔ some x.stem = z := by
  change ((e.name (letter e x.stem)).val z).atCond p ↔ _
  rw [letter,(e.full _).choose_spec]
  rfl

theorem history (x : Step T) : (pack e x).History x.stem := by
  intro p l z k
  cases (pick_iff e x p z).mp k
  exact ⟨Value.down _ l x.ok,fun _ h => ⟨_,rfl,Option.some.inj h ▸ le_rfl⟩⟩

theorem pack_le {x y : Step T} :
    x.pack e ≤ y.pack e ↔ x.base ≤ y.base ∧ x.stem ≤ y.stem := by
  constructor
  · intro h
    obtain ⟨s,r,k⟩ := ((history e y).down h _ le_rfl _ ((pick_iff e x ..).mpr rfl)).2 _ rfl
    cases Option.some.inj r
    exact ⟨h.1,k⟩
  rintro ⟨l,s⟩
  refine ⟨l,?_⟩
  intro p g z w k m
  cases (pick_iff e x p z).mp k
  cases (pick_iff e y p w).mp m
  exact (T.le_at ..).mpr fun _ n _ =>
    ⟨Value.down _ (n.trans g) x.ok,fun _ b => ⟨_,rfl,Option.some.inj b ▸ s⟩⟩

theorem below (u : Fiber e) : ∃ x : Step T, x.pack e ≤ u := by
  obtain ⟨p,l,z,d⟩ := u.choose u.base
  obtain ⟨q,m,s,k,r,_⟩ := T.advance z p countable_empty
  let x : Step T := ⟨q,s,r⟩
  refine ⟨x,m.trans l,?_⟩
  intro w g y t b f
  cases (pick_iff e x w y).mp b
  cases (e.name u.letter).single w z t (Value.down _ (g.trans m) d) f
  exact Value.down _ g k

def New (s t : Stem a b c) (A : Set c.ToType) : Prop :=
  s.top < t.top ∧ ∀ i, s.top < i → i ≤ t.top → A ⊆ t.node i

theorem grow (x : Step T) {A : Set c.ToType} (cnt : A.Countable) :
    ∃ y : Step T, y.base = x.base ∧ y.stem ≤ x.stem ∧ New x.stem y.stem A := by
  obtain ⟨s,l,g,sub,old,next⟩ := x.stem.append T.cuts cnt
  have ok : (T.active (some s)).atCond x.base := by
    apply (T.active_at ..).mpr
    intro δ d lim
    have u := old δ d lim
    rw [T.local_test δ s.rows x.stem.rows (fun i v => l.2 i (v.trans u))]
    exact (T.active_at ..).mp x.ok δ u lim
  exact ⟨⟨x.base,s,ok⟩,rfl,l,g,fun i h k => (next i h).antisymm k ▸ sub⟩

theorem New.extend {s t r : Stem a b c} {A : Set c.ToType} (h : New s t A) (k : r ≤ t) :
    New s r A := by
  refine ⟨h.1.trans_le k.1,?_⟩
  intro i l g
  rcases le_total i t.top with m|m
  · unfold Stem.node
    rw [k.2 i m]
    exact h.2 i l m
  apply Subset.trans _ (r.sub m g)
  unfold Stem.node
  rw [k.2 t.top le_rfl]
  exact h.2 _ h.1 le_rfl

end Step

structure Request (e : Mix.Coding T.system E) where
  step : Step T
  point : c.ToType
  dense : Set (Fiber e)
  many : Dense dense

namespace Request
variable {e} (z : Request e)

abbrev Reply (e : Mix.Coding T.system E) := Option (Fiber e × Step T)

def Good (t : Finset c.ToType) (p : P) : Reply e → Prop
  | none => ¬Compatible p z.step.base
  | some (v,y) => v ∈ z.dense ∧ y.pack e ≤ v ∧ v ≤ z.step.pack e ∧ p ≤ y.base ∧
    Step.New z.step.stem y.stem (insert z.point (↑t : Set _))

theorem many_good (t : Finset c.ToType) (p : P) : ∃ q ≤ p, ∃ x, z.Good t q x := by
  by_cases k : Compatible p z.step.base
  · obtain ⟨r,l,m⟩ := k
    obtain ⟨w,b,g,n⟩ := z.step.grow (t.countable_toSet.insert z.point)
    obtain ⟨x,h,d⟩ := z.many ((w.pack e).shift r)
    have j := h.trans (Fiber.shift_le (show r ≤ w.base from b.symm ▸ m))
    obtain ⟨y,k⟩ := Step.below e x
    have g' := (Step.pack_le e).mp (k.trans j)
    refine ⟨y.base,(Fiber.base_le k).trans ((Fiber.base_le h).trans l),some (x,y),
      d,k,j.trans ((Step.pack_le e).mpr ⟨b.le,g⟩),le_rfl,n.extend g'.2⟩
  exact ⟨p,le_rfl,none,k⟩

theorem choice_good (t : Finset c.ToType) :
    ∃ D : PsiBool.Choice P (Reply e), ∀ p x, D.pick p x → z.Good t p x := by
  apply PsiBool.Choice.choose _ (z.many_good t)
  intro p q x l h
  cases x with
  | none => exact fun ⟨r,u,v⟩ => h ⟨r,u.trans l,v⟩
  | some x => exact ⟨h.1,h.2.1,h.2.2.1,l.trans h.2.2.2.1,h.2.2.2.2⟩

def decide (t : Finset c.ToType) := (z.choice_good t).choose

def result : Forced.Requests P c.ToType :=
  fun p t => {x | ∃ v y, (z.decide t).pick p (some (v,y)) ∧ x ∈ y.stem.node y.stem.top}

theorem result_small (p : P) (t : Finset c.ToType) : (z.result p t).Countable := by
  by_cases h : ∃ v y, (z.decide t).pick p (some (v,y))
  · obtain ⟨v,y,h⟩ := h
    apply (y.stem.good _ le_rfl).small.mono
    rintro x ⟨u,w,g,xw⟩
    cases Option.some.inj ((z.decide t).one h g)
    exact xw
  exact (show z.result p t = ∅ from eq_empty_of_forall_notMem
    (fun _ ⟨v,y,k,_⟩ => h ⟨v,y,k⟩)) ▸ countable_empty

theorem result_sub {p q : P} {t : Finset c.ToType} (l : q ≤ p)
    (h : ∃ x, (z.decide t).pick p x) : z.result q t ⊆ z.result p t := by
  obtain ⟨x,m⟩ := h
  rintro a ⟨v,y,k,ay⟩
  cases (z.decide t).one ((z.decide t).down l m) k
  exact ⟨_,_,m,ay⟩

end Request

end
end PaperII.CHFirst
