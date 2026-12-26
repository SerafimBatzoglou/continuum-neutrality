import PaperII.HighPathDense
import PaperII.HighRandomAlgebra
import Neutral.PullCube
import Neutral.ReflectTree

/-!
# Transport between named random algebras

The base changes by projection and the cube by pointwise
measure-preserving embedding. Arbitrary joins can be compared
locally using only countably many representatives at once.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P}  {κ : K}
  {r s : Cond P Y}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}

theorem upper {V : I → Value (Cond P X)} {f : Point P → Neutral.Random.Event X}
    (h : Track f) (b : ∀ i, ∀ᶠ G in generic p, val t (V i) G ≤ f G) :
    ∀ᶠ G in generic p, val t (⨆ i, V i) G ≤ f G := by
  let v := ⨆ i, V i
  by_contra k
  obtain ⟨q,l,d⟩ := ((depicts t v).tracked.le h).obtain k
  obtain ⟨r,m,e⟩ := ((depicts t v).tracked.diff h).condition t
    (d.mono fun _ i z => i (sdiff_eq_bot_iff.mp z))
  obtain ⟨s,n,i,x⟩ := (Value.some_at ..).mp
    (((depicts t v).at_iff r).mpr (e.mono fun _ j => j.le.trans sdiff_le)) r le_rfl
  obtain ⟨_,a,c,y,w,z⟩ := (s.pos.and ((Cond.event_le n).and
    ((e.filter_mono (generic_mono n.1)).and ((((depicts t _).at_iff s).mp x).and
      ((b i).filter_mono (generic_mono (n.1.trans (m.trans l)))))))).exists
  exact a (le_bot_iff.mp ((le_inf (w.trans z) (c.trans (y.le.trans inf_le_right))).trans_eq
    inf_compl_eq_bot))

theorem reduced (t : Traces P) (V : I → Value (Cond P X)) (p : P) :
    ∃ q ≤ p, ∃ s : Set I, s.Countable ∧ ∀ᶠ G in generic q,
      val t (⨆ i, V i) G ≤ ⨆ j : s, val t (V j.val) G := by
  obtain ⟨q,l,s,c,b⟩ := reduce t (fun i => (depicts t (V i)).tracked) p
  have := c.to_subtype
  exact ⟨q,l,s,c,upper (Track.iSup (fun j : s => (depicts t (V j.val)).tracked)) b⟩

abbrev LiftCube (X Y : Type) := Neutral.Random.Embeds (Neutral.Random.cube X) (Neutral.Random.cube Y)

structure Bridge (π : Projection R P) (X Y : Type) where
  act : Point R → LiftCube X Y
  move : ∀ {f : Point P → Neutral.Random.Event X}, Track f →
    Track (fun G => (act G).send (f (push π G)))

namespace Bridge
variable (b : Bridge π X Y) (t : Traces P) (u : Traces R)

def send (v : Value (Cond P X)) : Value (Cond R Y) :=
  truth (fun G => (b.act G).send (val t v (push π G)))

include u in
theorem depicts_send (v : Value (Cond P X)) :
    Depicts (b.send t v) (fun G => (b.act G).send (val t v (push π G))) :=
  (b.move (depicts t v).tracked).depicts u

include u in
theorem mono : Monotone (b.send t) := by
  intro v w h
  apply ((b.depicts_send t u v).le u (b.depicts_send t u w)).mpr
  intro r
  filter_upwards [(HighRandom.projection π r).eventually
    (((depicts t v).le t (depicts t w)).mp h _)] with G d
  exact ((b.act G).order ..).mpr d

include u in
theorem order (s : Function.Surjective π.proj) (v w : Value (Cond P X)) :
    b.send t v ≤ b.send t w ↔ v ≤ w := by
  refine ⟨fun k => ((depicts t v).le t (depicts t w)).mpr ?_,fun h => b.mono t u h⟩
  intro p
  obtain ⟨r,rfl⟩ := s p
  apply (reflect π ((depicts t v).tracked.le (depicts t w).tracked) r).mp
  filter_upwards [((b.depicts_send t u v).le u (b.depicts_send t u w)).mp k r] with G l
  exact ((b.act G).order ..).mp l

include u in
theorem join (V : I → Value (Cond P X)) :
    b.send t (⨆ i, V i) = ⨆ i, b.send t (V i) := by
  let w := ⨆ i, b.send t (V i)
  refine le_antisymm (((b.depicts_send t u _).le u (depicts u w)).mpr ?_)
    (iSup_le fun i => b.mono t u (le_iSup V i))
  intro r
  apply local_generic
  intro a _
  obtain ⟨q,l,s,c,k⟩ := reduced t V (π.proj a)
  obtain ⟨d,m,n⟩ := π.lift a q l
  have := c.to_subtype
  have y (i : s) := ((b.depicts_send t u (V i.val)).le u (depicts u w)).mp
    (le_iSup (fun j => b.send t (V j)) i.val) d
  refine ⟨d,m,?_⟩
  filter_upwards [(HighRandom.projection π d).eventually
    (k.filter_mono (generic_mono n)),eventually_countable_forall.mpr y] with G e z
  refine (((b.act G).order ..).mpr e).trans ?_
  rw [(b.act G).sups]
  exact iSup_le z
include u in
theorem link {v : Value (Cond P X)} {w : Value (Cond R Y)}
    {f g} (i : Depicts v f) (j : Depicts w g)
    (k : ∀ G, g G = (b.act G).send (f (push π G))) : b.send t v = w := by
  have m : Depicts (b.send t v) g := by
    apply (b.depicts_send t u v).similar
    intro r
    filter_upwards [(HighRandom.projection π r).eventually
      (i.eq t (depicts t v) (π.proj r))] with G e
    rw [k,e]
  exact le_antisymm ((m.le u j).mpr fun _ => Eventually.of_forall fun _ => le_rfl)
    ((j.le u m).mpr fun _ => Eventually.of_forall fun _ => le_rfl)

include u in
theorem inf (v w : Value (Cond P X)) :
    b.send t (v ⊓ w) = b.send t v ⊓ b.send t w :=
  b.link t u ((depicts t v).inf (depicts t w))
    ((b.depicts_send t u v).inf (b.depicts_send t u w)) fun G => ((b.act G).inf ..).symm

include u in
theorem compl (v : Value (Cond P X)) :
    b.send t vᶜ = (b.send t v)ᶜ :=
  b.link t u ((depicts t v).compl t) ((b.depicts_send t u v).compl u)
    fun G => ((b.act G).compl ..).symm

include u in
theorem const (φ : Prop) :
    b.send t (Value.const (Cond P X) φ) = Value.const (Cond R Y) φ := by
  by_cases h : φ
  · rw [eq_true h]
    exact b.link t u Depicts.top Depicts.top fun G => ((b.act G).truth True).symm
  rw [eq_false h]
  exact b.link t u Depicts.bot Depicts.bot fun G => (b.act G).bottom.symm

def table (T : Input (Cond P X)) : Input (Cond R Y) := b.send t ∘ T

include u in
theorem tree (s : Function.Surjective π.proj) (T : Input (Cond P X)) :
    TreeLaw (b.table t T) ↔ TreeLaw T := by
  rw [← Neutral.Random.laws,← Neutral.Random.laws]
  simp only [Neutral.Random.Laws,table,Neutral.Random.placed,Neutral.Random.edgeVal,
    Function.comp_apply,← b.inf t u,← b.const t u,← b.join t u,b.order t u s]

end Bridge

end Rain

end
end PaperII.HighPath
