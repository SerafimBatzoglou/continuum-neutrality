import PaperII.HighPathBridge
import Neutral.CopyCost

/-!
# Copying a residual tree and preserving its costs
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P}   {κ : K}
  {r s : Cond P Y}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Neutral.Random (edgeVal placed keep Good closeList decisions recover)
variable {T : Input (Cond P X)} {W : Listing (Cond P X)} {x y : Node}

def bond (T : Input (Cond P X)) (W : Listing (Cond P X)) (x y : Node) :=
  (keep T W x ⊓ keep T W y) ⊓ edgeVal T x y

theorem bond_iff (e : Entries T W) {r : Cond P X} :
    (bond T W x y).atCond r ↔ Survives T W r x ∧ Survives T W r y ∧ Rel T r x y :=
  ⟨fun m => ⟨(Neutral.Random.survives e).mp m.1.1,
    (Neutral.Random.survives e).mp m.1.2,m.2⟩,
   fun m => ⟨⟨(Neutral.Random.survives e).mpr m.1,
    (Neutral.Random.survives e).mpr m.2.1⟩,m.2.2⟩⟩

def cost (t : Traces P) (T : Input (Cond P X)) (W : Listing (Cond P X))
    (x y : Node) (G : Point P) := vol (val t (bond T W x y) G)

theorem volume (a : LiftCube X Y) (e : Neutral.Random.Event X) : vol (a.send e) = vol e :=
  (vol_eq (Neutral.Random.realize _).choose_spec).trans
    ((a.mass (Neutral.Random.realize e).choose_spec
      (Neutral.Random.realize _).choose_spec).symm.trans
        (vol_eq (Neutral.Random.realize e).choose_spec).symm)

namespace Bridge
variable (b : Bridge π X Y) (t : Traces P) (u : Traces R)

def copy (W : Listing (Cond P X)) : Listing (Cond R Y) :=
  decisions fun i x => b.send t (closeList W i x)

include u in
theorem entries (h : Entries T W) : Entries (b.table t T) (b.copy t W) := by
  apply Good.valid
  have e := Neutral.Random.good h
  refine ⟨fun i x => b.mono t u (e.1 i x),?_,?_⟩
  · intro i x y l
    rw [← b.inf t u]
    exact b.mono t u (e.2.1 i x y l)
  intro i x j
  rw [← b.join t u]
  exact b.mono t u (e.2.2 i x j)

include u in
theorem copied (T : Input (Cond P X)) (W : Listing (Cond P X)) (x y) :
    bond (b.table t T) (b.copy t W) x y = b.send t (bond T W x y) := by
  simp only [bond,Neutral.Random.keep,placed,edgeVal,copy,recover,table,Function.comp_apply,b.inf t u,
    b.compl t u,b.join t u]

theorem cost_eq (T : Input (Cond P X)) (W : Listing (Cond P X)) (x y) (r : R) :
    ∀ᶠ G in generic r, cost u (b.table t T) (b.copy t W) x y G = cost t T W x y (push π G) := by
  unfold cost
  rw [b.copied t u]
  filter_upwards [(depicts u _).eq u (b.depicts_send t u (bond T W x y)) r] with G k
  rw [k,volume]

def plain (π : Projection R P) (X : Type) : Bridge π X X where
  act _ := ⟨id,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ => rfl,
    fun _ => rfl,fun h k => (vol_eq h).symm.trans (vol_eq k)⟩
  move := by
    intro f h
    obtain ⟨e,i⟩ := h.code
    apply (track (pull π e)).congr
    intro r
    filter_upwards [eval_pull π e r,(HighRandom.projection π r).eventually
      (i (π.proj r))] with G a k
    exact (a.trans k).symm

include u in
theorem plain_iff {a : R} {r : Cond P X} (h : π.proj a = r.stem)
    (v : Value (Cond P X)) :
    ((plain π X).send t v).atCond (above π a r h) ↔ v.atCond r := by
  rw [((plain π X).depicts_send t u v).at_iff,(depicts t v).at_iff,← h,
    ← reflect π ((track r.event).le (depicts t v).tracked) a]
  constructor
  · intro k
    filter_upwards [eval_pull π r.event a,k] with G i d
    exact i.ge.trans d
  intro k
  filter_upwards [eval_pull π r.event a,k] with G i d
  exact i.le.trans d

end Bridge

end Rain

end
end PaperII.HighPath
