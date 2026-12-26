import PaperII.HighPathStep
import PaperII.HighPathJoint

/-!
# Encoding and decoding the small-cube schedule
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {D : Type} {θ ρ κ : K}

open Neutral.Jobs (TreeBits)

def encoded (t : Traces P) (T : Input (Cond P Y)) : TreeBits Y → Value P :=
  fun j => ((code t (T j.1) j.2.1).val j.2.2)

def select (x : X → Value P) [Nonempty X] : Mix.Name P X :=
  if h : ∃ n : Mix.Name P X, n.val = x then h.choose else Mix.Name.pure (Classical.arbitrary X)

def unpack (x : TreeBits Y → Value P) (f : Field) : Event P Y :=
  let _ := cut_nonempty Y
  fun n => select fun c => x (f,n,c)

def decoded (x : TreeBits Y → Value P) : Input (Cond P Y) :=
  fun f => truth (eval (unpack x f))

theorem reflect_name [Nonempty X] (π : Projection R P) (s : Function.Surjective π.proj)
    (a : Mix.Name R X) (x : X → Value P)
    (h : ∀ y, a.val y = BooleanTest.pull π (x y)) (r : R) :
    ∀ᶠ G in generic r, read a G = read (select x) (push π G) := by
  have u (r : R) (y : X) : (a.val y).atCond r ↔ (x y).atCond (π.proj r) := by
    rw [h]
    exact Iff.rfl
  have k : ∃ n : Mix.Name P X, n.val = x := by
    refine ⟨⟨x,?_,?_⟩,rfl⟩
    · intro p i j l m
      obtain ⟨v,rfl⟩ := s p
      exact a.single v i j ((u _ _).mpr l) ((u _ _).mpr m)
    intro p
    obtain ⟨v,rfl⟩ := s p
    obtain ⟨q,l,y,e⟩ := a.total v
    exact ⟨π.proj q,π.mono l,y,(u _ _).mp e⟩
  have g : (select x).val = x := by rw [select,dite_eq_left k]; exact k.choose_spec
  apply local_generic
  intro v _
  obtain ⟨q,l,y,e⟩ := a.total v
  have m : ((select x).val y).atCond (π.proj q) := by rw [g]; exact (u _ _).mp e
  refine ⟨q,l,?_⟩
  filter_upwards [read_at e,(HighRandom.projection π q).eventually (read_at m)] with G b c
  exact b.trans c.symm

theorem recovered (t : Traces P) (u : Traces R) (π : Projection R P)
    (s : Function.Surjective π.proj) (x : TreeBits Y → Value P)
    (T : Input (Cond R Y)) (e : encoded u T = fun j => BooleanTest.pull π (x j)) :
    T = (Bridge.plain π Y).table t (decoded x) := by
  let _ := cut_nonempty Y
  funext f
  let b := Bridge.plain π Y
  have m := b.depicts_send t u (decoded x f)
  have i (r : R) : ∀ᶠ G in generic r,
      val u (T f) G = val t (decoded x f) (push π G) := by
    have o (n : ℕ) := reflect_name π s (code u (T f) n) (fun c => x (f,n,c))
      (fun y => congrFun e (f,n,y)) r
    filter_upwards [eventually_countable_forall.mpr o,(HighRandom.projection π r).eventually
      (Track.val_eq t (track (unpack x f)) (π.proj r))] with G k g
    refine Eq.trans ?_ g.symm
    unfold val eval
    apply congrArg (Neutral.Random.fromCuts (J := Y))
    funext n
    exact k n
  have d : Depicts (b.table t (decoded x) f) (val u (T f)) := m.similar i
  exact le_antisymm (((depicts u _).le u d).mpr fun _ => Eventually.of_forall fun _ => le_rfl)
    ((d.le u (depicts u _)).mpr fun _ => Eventually.of_forall fun _ => le_rfl)

end Rain

end
end PaperII.HighPath
