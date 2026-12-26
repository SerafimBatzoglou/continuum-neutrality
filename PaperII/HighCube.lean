import PaperII.HighCubePanels

/-!
# Reducing a named random tree table to a cube of size ℵ₁

Use a common variable coordinate injection for all the fields of the
table. It suffices to cover each finite panel densely, without requiring
a single condition to decide the table's entire coordinate set.
-/
namespace PaperII.HighPath.Rain
open Continuum Set Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
open scoped Classical
noncomputable section
variable {P X Y : Type} [Preorder P]

open Cube

theorem reduction (t : Traces P) (g : ℵ₁ ≤ #X) (T : Input (Cond P X)) :
    ∃ U : Input (Cond P Level), ∃ b : Bridge (idProj P) Level X, b.table t U = T := by
  have : Nonempty X := mk_ne_zero_iff.mp ((aleph_pos _).trans_le g).ne'
  let _ := cut_nonempty X
  let _ := cut_nonempty Level
  let v := fun i => HighRandom.code t (T i)
  let W := PhiTree.Field × ℕ × ℕ
  have size : #W ≤ ℵ₁ := by
    have n := mk_nat.le.trans aleph0_lt_aleph_one.le
    exact Continuum.Iteration.ListName.prod aleph0_lt_aleph_one.le fields_small
      (Continuum.Iteration.ListName.prod aleph0_lt_aleph_one.le n n)
  let d : W → Point P → X :=
    fun w G => witness (HighRandom.read (v w.1 w.2.1) G) w.2.2
  have loc (w : W) : Located (d w) :=
    (located_read (v w.1 w.2.1)).map fun s => witness s w.2.2
  obtain ⟨j,l,h⟩ := selection g size d loc
  let b := bridge j l
  choose w e using fun i n => retrieve j (v i n) (fun k => h (i,n,k))
  let U : Input (Cond P Level) := fun i => truth (eval (w i))
  refine ⟨U,b,?_⟩
  funext i
  have same (p : P) : ∀ᶠ G in generic p,
      (b.act G).send (val t (U i) (push (idProj P) G)) = val t (T i) G := by
    filter_upwards [push_eq p,(track (w i)).val_eq t p,
      eventually_countable_forall.mpr (fun n => e i n p)] with G a z c
    rw [a,show val t (U i) G = eval (w i) G from z]
    exact transport (j G) (fun n => HighRandom.read (w i n) G)
      (fun n => HighRandom.read (v i n) G) c
  have left := b.depicts_send t t (U i)
  have right := depicts t (T i)
  exact le_antisymm ((left.le t right).mpr fun p => (same p).mono fun _ a => a.le)
    ((right.le t left).mpr fun p => (same p).mono fun _ a => a.ge)

end
end PaperII.HighPath.Rain
