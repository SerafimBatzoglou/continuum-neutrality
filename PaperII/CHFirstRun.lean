import PaperII.CHFirstModel

/-! # An internal generic chain meeting every terminal test eventually -/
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

variable {m} {S : Set (World e)} {G : Set P} {ι : Type} {D : ι → LadderTable}

structure Run (m : Marks e) (S : Set (World e)) (G : Set P) (u : Fiber e)
    (D : ι → LadderTable) (target : Word) (F : ℕ → Step T) : Prop where
  base : ∀ n, (F n).base ∈ G
  known : ∀ n, Known S (F n)
  first : HighPath.Tag.next u ∈ S
  start : (F 0).pack e ≤ u
  decr : ∀ n, (F (n+1)).pack e ≤ (F n).pack e
  rise : ∀ n, (F n).stem.top < (F (n+1)).stem.top
  meet : ∀ d ∈ Model.asks S, ∃ v ∈ d, HighPath.Tag.next v ∈ S ∧ ∃ n, (F n).pack e ≤ v
  cover : ∀ x ∈ m.points S, ∃ n, x ∈ (F n).stem.node (F n).stem.top
  pass : ∀ j, ∃ k : ℕ, ∀ n ≥ k, ∀ i, (F n).stem.top < i → i ≤ (F (n+1)).stem.top →
    ACode.Pass (D j) a b ((F (n+1)).stem.node i) (m.points S) target

theorem Model.run (M : Model m S) (g : Generic S G) {u : Fiber e}
    (hu : HighPath.Tag.next u ∈ S) (bu : u.base ∈ G)
    {r : P} (lb : ∀ p ∈ G, r ≤ p)
    [Countable ι] (l : Game.Cuts.Ladders a b (m.points S) D) (target : Word) :
    ∃ F, Run m S G u D target F := by
  obtain ⟨w,k,v,b0⟩ := M.start u hu G g bu
  let X := {x : Step T // Known S x ∧ x.base ∈ G}
  obtain ⟨pt,tp⟩ := M.small.exists_eq_range M.point
  obtain ⟨d,td⟩ := M.listing
  have md (n) : d n ∈ Model.asks S := td.symm ▸ mem_range_self n
  have mp (n) : pt n ∈ m.points S := tp.symm ▸ mem_range_self n
  let z (n : ℕ) (x : X) : Request e := ⟨x.val,pt n,d n,(md n).2⟩
  obtain ⟨f,i⟩ := Countable.exists_injective_nat ι
  let B (n : ℕ) := {j : ι | f j ≤ n}
  have go (n : ℕ) (x : X) : ∃ y : X, (z n x).Hit S G y.val ∧
      ∀ t, x.val.stem.top < t → t ≤ y.val.stem.top → ∀ j ∈ B n,
        ACode.Pass (D j) a b (y.val.stem.node t) (m.points S) target := by
    have : Finite (B n) := ((finite_Iic n).preimage i.injOn).to_subtype
    have l' : Game.Cuts.Ladders a b (m.points S) (fun j : B n => D j.val) :=
      ⟨fun j => l.mu j.val,fun j => l.a j.val,fun j => l.b j.val,fun j => l.c j.val⟩
    obtain ⟨a,y⟩ := M.play (z n x) x.property.1 (mp n) (md n).1
    obtain ⟨t,h,p⟩ := (z n x).move a y g x.property.2 lb M.small M.ini M.sub l' target
    exact ⟨⟨t,h.known,h.base⟩,h,fun i c r j k => p _ c r ⟨j,k⟩⟩
  choose next' ok using go
  let A (n : ℕ) : X := Nat.rec (motive := fun _ => X) ⟨w,k,v⟩ next' n
  let F (n : ℕ) := (A n).val
  have hits (n : ℕ) : (z n (A n)).Hit S G (F (n+1)) := (ok n (A n)).1
  refine ⟨F,fun n => (A n).property.2,fun n => (A n).property.1,hu,b0,
    fun n => (hits n).below,fun n => (hits n).grow.1,?_,?_,?_⟩
  · intro D m
    obtain ⟨n,rfl⟩ := show D ∈ range d from td ▸ m
    obtain ⟨v,h,k,l⟩ := (hits n).witness
    exact ⟨v,h,k,n+1,l⟩
  · intro x h
    obtain ⟨n,rfl⟩ := show x ∈ range pt from tp ▸ h
    exact ⟨n+1,(hits n).grow.2 _ (hits n).grow.1 le_rfl (mem_singleton _)⟩
  exact fun j => ⟨f j,fun n k i g h => (ok n (A n)).2 i g h j k⟩

namespace Run
variable {u : Fiber e} {target : Word} {F : ℕ → Step T}
  (R : Run m S G u D target F)
include R

theorem down : Antitone (fun n => (F n).pack e) := antitone_nat_of_succ_le R.decr

theorem extends_stem : Antitone (fun n => (F n).stem) :=
  fun _ _ l => ((Step.pack_le e).mp (R.down l)).2

theorem filter :
    ∃ H, Towers.Meets (inferInstance : Preorder (Fiber e)) (HighPath.Tag.next ⁻¹' S)
      (after ⁻¹' S) H ∧ u ∈ H ∧ ∀ y ∈ H, ∃ n, (F n).pack e ≤ y := by
  let H := {y : Fiber e | HighPath.Tag.next y ∈ S ∧ ∃ n, (F n).pack e ≤ y}
  refine ⟨H,⟨fun _ a => a.1,?_,?_,?_⟩,⟨?_,0,R.start⟩,fun _ a => a.2⟩
  · rintro x ⟨_,i,l⟩ y ⟨_,j,g⟩
    exact ⟨(F (max i j)).pack e,⟨R.known _,max i j,le_rfl⟩,
      (R.down (le_max_left i j)).trans l,(R.down (le_max_right i j)).trans g⟩
  · rintro x ⟨_,i,l⟩ y a g
    exact ⟨a,i,l.trans g⟩
  · intro d a b
    obtain ⟨y,h,k,n,j⟩ := R.meet d ⟨a,b⟩
    exact ⟨y,⟨k,n,j⟩,h⟩
  exact R.first

end Run

end
end PaperII.CHFirst
