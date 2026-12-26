import PaperII.HighSecondSides

/-! # Extending a finite board on a prescribed side -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

namespace Board
variable {b : Board X} {s : State X} {x : X} {d : Bool} {u v : Twig} {n m : ℕ}

def Fixed (b : Board X) (x : X) (d : Bool) := ∀ a ∈ b.data, a.1 = x → a.2.1 = d

theorem line (a : (x,d,Mark.branch u) ∈ b.data) (h : (x,d,Mark.branch v) ∈ b.data) :
    u.Same v ∨ v.Same u := (b.valid _ a _ h rfl).2

theorem color (a : (x,d,Mark.paint u n) ∈ b.data) (h : (x,d,Mark.paint v n) ∈ b.data)
    (l : u.Same v) : u = v :=
  (show (u = v → n = n) ∧ (n = n → u.Same v ∨ v.Same u → u = v) from
    (b.valid _ a _ h rfl).2).2 rfl (Or.inl l)

theorem tip (f : Fixed b x d) (h : ∀ a ∈ b.data, Seen s a) :
    ∃ y, y.Near (s (x,d)) ∧ y.len = (s (x,d)).len ∧ agrees b (x,d,.branch y) := by
  let t := s (x,d)
  let S := {y : Twig | (x,d,Mark.branch y) ∈ b.data}
  have fin : S.Finite := by
    have inj : Function.Injective (fun y => (x,d,Mark.branch y)) := by
      intro a b e
      exact Mark.branch.inj (Prod.mk.inj (Prod.mk.inj e).2).2
    exact b.data.finite_toSet.preimage inj.injOn
  have ex : ∃ r, r.Near t ∧ ∀ z ∈ S, z.Same r := by
    by_cases e : S.Nonempty
    · obtain ⟨r,m,k⟩ := fin.exists_maximalFor Twig.len S e
      refine ⟨r,h _ m,?_⟩
      intro z a
      rcases line (b := b) (x := x) (d := d) (u := z) (v := r) a m with l|l
      · exact l
      exact (l.eq (k a l.1)) ▸ Twig.Same.refl _
    exact ⟨Twig.root,(Twig.root_same _).near,fun z a => (e ⟨z,a⟩).elim⟩
  obtain ⟨r,m,k⟩ := ex
  refine ⟨r.patch t,Twig.patch_near m,rfl,?_⟩
  rintro ⟨x',d',z⟩ a e
  have u : d' = d := f _ a e
  change x' = x at e
  subst x' d'
  refine ⟨rfl,?_⟩
  cases z with
  | bit => trivial
  | paint _ _ => trivial
  | branch y => exact Or.inl ((k y a).trans (Twig.patch_low m.1))

theorem fresh (f : Fixed b x d) (u : Twig)
    (no : ¬ ∃ n, (x,d,Mark.paint u n) ∈ b.data) :
    ∃ n, agrees b (x,d,.paint u n) := by
  let tag : Mark → ℕ
    | .paint _ k => k
    | _ => 0
  obtain ⟨n,m⟩ := (b.data.image (fun a => tag a.2.2)).finite_toSet.exists_notMem
  refine ⟨n,?_⟩
  rintro ⟨x',d',z⟩ a e
  have l : d' = d := f _ a e
  change x' = x at e
  subst x' d'
  refine ⟨rfl,?_⟩
  cases z with
  | bit => trivial
  | branch _ => trivial
  | paint y k =>
    refine ⟨?_,?_⟩
    · intro eq
      change y = u at eq
      subst y
      exact (no ⟨k,a⟩).elim
    intro eq
    change k = n at eq
    subst k
    exact (m (Finset.mem_image_of_mem (fun a => tag a.2.2) a)).elim

end Board
end
end PaperII.HighSecond
