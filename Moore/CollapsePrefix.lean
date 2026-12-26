import Moore.Wide
import Moore.Counting
import Moore.RelativeBase

/-!
# Countable initial pieces of the branch list

Each listed branch is deleted only above its index. The undecided part
of a condition is ignored. Empty rows allow a list even for barren trees.
-/
namespace Moore.PhiTree.Collapse
open Branches Set Cardinal
open Continuum (Compatible)
open scoped Classical
noncomputable section
variable {X : Type} {T : Tree X}

structure Prefix (T : Tree X) where
  stop : Level
  row : Level → Option (Branch T)

namespace Prefix

instance : Preorder (Prefix T) where
  le q p := p.stop ≤ q.stop ∧ ∀ i < p.stop, q.row i = p.row i
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,fun i l =>
    (h.2 i (l.trans_le k.1)).trans (k.2 i l)⟩

def Active (q : Prefix T) (x : X) : Prop :=
  T.ht x ≤ q.stop ∧ x ∈ Residual q.row

theorem down {p q : Prefix T} {x : X} (h : q ≤ p) (m : p.Active x) :
    q.Active x := by
  refine ⟨m.1.trans h.1,?_⟩
  intro i hi B eq
  apply m.2 i hi B
  exact (h.2 i (hi.trans_le m.1)).symm.trans eq

theorem reach (p : Prefix T) (i : Level) : ∃ q ≤ p, i ≤ q.stop :=
  ⟨⟨max p.stop i,p.row⟩,⟨le_max_left ..,fun _ _ => rfl⟩,le_max_right ..⟩

theorem bound (s : Set (Prefix T)) (h : s.Countable)
    (dir : DirectedOn (· ≥ ·) s) : ∃ r : Prefix T, ∀ p ∈ s, r ≤ p := by
  obtain ⟨δ,lt⟩ := exists_strict_bound (h.image stop)
  have at_i (i : Level) : ∃ v, ∀ p ∈ s, i < p.stop → v = p.row i := by
    by_cases e : ∃ p ∈ s, i < p.stop
    · obtain ⟨p,hp,l⟩ := e
      refine ⟨p.row i,?_⟩
      intro q hq m
      obtain ⟨r,_,a,b⟩ := dir _ hp _ hq
      exact (a.2 i l).symm.trans (b.2 i m)
    exact ⟨none,fun p hp l => False.elim (e ⟨p,hp,l⟩)⟩
  choose v ok using at_i
  exact ⟨⟨δ,v⟩,fun p hp =>
    ⟨(lt _ (mem_image_of_mem stop hp)).le,fun i l => ok i p hp l⟩⟩

theorem list (p : Prefix T) (B : Branch T) :
    ∃ q ≤ p, p.stop < q.stop ∧ q.row p.stop = some B := by
  obtain ⟨j,l⟩ := exists_strict_bound (countable_singleton p.stop)
  exact ⟨⟨j,Function.update p.row p.stop (some B)⟩,
    ⟨(l _ rfl).le,fun _ h => Function.update_of_ne h.ne _ _⟩,
    l _ rfl,Function.update_self ..⟩

theorem split {I : Type} {b : Prefix T} {q : I → Prefix T} {x : I → X}
    (big : Relative.Big q x b) (ok : ∀ i, (q i).Active (x i))
    (r : Prefix T) (rb : r ≤ b) :
    ∃ i j, Compatible r (q i) ∧ Compatible r (q j) ∧
      ¬T.rel (x i) (x j) ∧ ¬T.rel (x j) (x i) := by
  by_contra! h
  have chain : Chain T (Relative.live q x r) := by
    rintro _ _ ⟨i,ci,rfl⟩ ⟨j,cj,rfl⟩
    exact or_iff_not_imp_left.mpr (h i j ci cj)
  obtain ⟨B,all⟩ := chain_to_branch chain (big r rb)
  obtain ⟨s,sr,lt,eq⟩ := list r B
  apply big s (sr.trans rb)
  apply ((segment_countable r.stop).image B.node).mono
  rintro _ ⟨i,⟨u,us,ui⟩,rfl⟩
  have e := all _ ⟨i,⟨u,us.trans sr,ui⟩,rfl⟩
  refine ⟨_,?_,e⟩
  exact le_of_not_gt (fun l => (down ui (ok i)).2 _ l B ((us.2 _ lt).trans eq) e)

end Prefix
end
end Moore.PhiTree.Collapse
