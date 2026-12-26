import PaperII.HighSecondArithmetic
import PaperII.HighSecondWrite

/-! # Many distinct reals from the first finite board -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

open Page
open Continuum (Value)
variable {T : Presentation P.F θ.ord}

theorem separate (T : Presentation P.F θ.ord) : SeparateReals (Cond _ T) κ := by
  have h : 1 < θ.ord := by simpa using (isSuccLimit_ord P.high.le).succ_lt P.pos
  obtain ⟨A,_⟩ := P.full h le_rfl
  let z : Index θ := Ordinal.ToType.mk ⟨1,h⟩
  let atom (j : Index κ) (n : ℕ) (d : Bool) : Atom (Site θ κ) Mark := ((z,j,n),d,.bit)
  let bit (j : Index κ) (n : ℕ) : Value (Cond _ T) := Value.close fun p =>
    atom j n true ∈ (active 1 p).data
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_nat.le).trans (mk_ord_toType ℵ₀).ge)
  let f (j : Index κ) := Function.extend e (bit j) (fun _ => ⊥)
  refine ⟨f,?_⟩
  intro p j k ne
  let W := (active 1 p).data.image fun a => a.1.2.2
  obtain ⟨n,m⟩ := (W.finite_toSet.exists_notMem)
  have fresh (x : Atom (Site θ κ) Mark) (l : x ∈ (active 1 p).data) : x.1.2.2 ≠ n := by
    rintro rfl
    exact m (Finset.mem_image_of_mem (fun a => a.1.2.2) l)
  have cl (t d) : clock (atom t n d).1 = 1 := by simp [atom,clock,z,Ordinal.ToType.toOrd]
  have fit : agrees (active 1 p) (atom j n true) :=
    fun x l a => (fresh x l (congrArg (fun s : Site θ κ => s.2.2) a)).elim
  obtain ⟨q,l,y⟩ := A.issue h p _ fit (cl j true) trivial (Or.inl rfl)
  have hit : atom j n true ∈ (active 1 q).data := by
    rw [y]
    exact (added fit).mpr (Or.inl rfl)
  have fit' : agrees (active 1 q) (atom k n false) := by
    intro x u a
    rw [y] at u
    rcases (added fit).mp u with rfl|u
    · exact (ne (congrArg (fun s : Site θ κ => s.2.1) a)).elim
    exact (fresh x u (congrArg (fun s : Site θ κ => s.2.2) a)).elim
  obtain ⟨r,t,v⟩ := A.issue h q _ fit' (cl k false) trivial (Or.inl rfl)
  have no : atom k n false ∈ (active 1 r).data := by
    rw [v]
    exact (added fit').mpr (Or.inl rfl)
  refine ⟨r,t.trans l,e n,?_⟩
  simp only [f,e.injective.extend_apply]
  constructor
  · exact fun s le => ⟨s,le_rfl,A.active_mono h (le.trans t) hit⟩
  intro s le yes
  obtain ⟨u,b,c⟩ := yes s le_rfl
  have eq : true = false :=
    ((active 1 u).valid _ c _ (A.active_mono h (b.trans le) no) rfl).1
  contradiction

theorem outcome (P : Program θ κ Y) :
    ∃ T : Presentation P.F θ.ord, Outcome (Cond _ T) θ κ := by
  obtain ⟨T,sz⟩ := P.prefixes le_rfl
  exact ⟨T,arithmetic T sz (separate T)⟩

end Program
end
end PaperII.HighSecond
