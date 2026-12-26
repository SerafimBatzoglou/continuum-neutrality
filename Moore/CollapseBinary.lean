import Moore.CollapsePrefix
import Moore.CollapseColor

/-!
# The binary splitting bound for the branch collapse

Along each real take a lower bound of a decreasing countable family
of lists. Choose a live node outside all the (countable) predecessor
sets of the chosen nodes. Comparability with those nodes forces this
new one above them. This injects the reals into the ground tree.
-/
namespace Moore.PhiTree.Collapse.Prefix
open Branches Set Cardinal
open Continuum (Compatible)
open scoped Classical
noncomputable section
variable {X : Type} {T : Tree X}

theorem thin (large : ℵ₁ < (2 : Cardinal.{0}) ^ ℵ₀) (size : #X ≤ ℵ₁) :
    Thin T (Active (T := T)) := by
  intro I q x b big ok
  by_contra! chain
  let Y := Set.Iic b
  have next (r : Y) : ∃ (f : Bool → Y) (a : Bool → I),
      (∀ d, (f d).val ≤ r.val ∧ (f d).val ≤ q (a d)) ∧
      ¬T.rel (x (a false)) (x (a true)) ∧ ¬T.rel (x (a true)) (x (a false)) := by
    obtain ⟨i,j,⟨p,hp,hi⟩,⟨s,hs,hj⟩,l,m⟩ := split big ok r r.property
    refine ⟨Bool.rec ⟨p,hp.trans r.property⟩ ⟨s,hs.trans r.property⟩,
      Bool.rec i j,?_,l,m⟩
    intro d
    cases d
    · exact ⟨hp,hi⟩
    · exact ⟨hs,hj⟩
  choose f a hf using next
  let w (z : Word) : ℕ → Y := Nat.rec (motive := fun _ => Y) ⟨b,show b ≤ b from le_rfl⟩ (fun n r => f r (z n))
  let u (z : Word) (n : ℕ) := (w z n).val
  let v (z : Word) (n : ℕ) := a (w z n) (z n)
  have le (z n) : u z (n+1) ≤ q (v z n) := ((hf (w z n)).1 (z n)).2
  have path (z : Word) : ∃ y, ∀ n, T.rel (x (v z n)) y := by
    have anti : Antitone (u z) := antitone_nat_of_succ_le
      (fun n => ((hf (w z n)).1 (z n)).1)
    obtain ⟨r,hr⟩ := bound (range (u z)) (countable_range _) (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨_,mem_range_self (max i j),anti (le_max_left ..),anti (le_max_right ..)⟩)
    let S := ⋃ n, {y | T.rel y (x (v z n))}
    have cnt : S.Countable := countable_iUnion (fun n => Wide.predecessor_countable T _)
    have miss : ¬ Relative.live q x r ⊆ S :=
      fun sub => big r (hr _ (mem_range_self 0)) (cnt.mono sub)
    obtain ⟨_,⟨i,⟨t,tr,ti⟩,rfl⟩,out⟩ := not_subset.mp miss
    refine ⟨x i,?_⟩
    intro n
    have notrel : ¬T.rel (x i) (x (v z n)) := fun h => out (mem_iUnion.mpr ⟨n,h⟩)
    have ne : x i ≠ x (v z n) := fun h => notrel (h ▸ T.refl _)
    exact chain i (v z n) ne ⟨t,ti,(tr.trans
      (hr _ (mem_range_self (n+1)))).trans (le z n)⟩ notrel
  choose y above using path
  have inj : Function.Injective y := by
    intro z z' e
    have agree (n : ℕ) (same : w z n = w z' n) : z n = z' n := by
      have l := above z n
      have m := above z' n
      unfold v at l m
      rw [e] at l
      rw [← same] at m
      by_contra ne
      rcases le_total (T.ht (x (a (w z n) (z n)))) (T.ht (x (a (w z n) (z' n)))) with h|h
      · have c := unique_below l m h
        cases u₁ : z n <;> cases u₂ : z' n <;>
          simp only [u₁,u₂] at c ne
        · exact ne trivial
        · exact (hf _).2.1 c
        · exact (hf _).2.2 c
        · exact ne trivial
      · have c := unique_below m l h
        cases u₁ : z n <;> cases u₂ : z' n <;>
          simp only [u₁,u₂] at c ne
        · exact ne trivial
        · exact (hf _).2.2 c
        · exact (hf _).2.1 c
        · exact ne trivial
    have same (n : ℕ) : w z n = w z' n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change f (w z n) (z n) = f (w z' n) (z' n)
        rw [agree n ih,ih]
    exact funext (fun n => agree n (same n))
  exact large.not_ge (word_card.ge.trans ((mk_le_of_injective inj).trans size))

end
end Moore.PhiTree.Collapse.Prefix
