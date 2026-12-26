import Moore.RelativeDelta

/-!
A chain of jointly possible singleton decisions produces a family
of split-off nodes with no two jointly compatible distinct labels.
-/
namespace Moore.Relative
open Set Branches Mixed
open Continuum (Compatible)
noncomputable section

variable {Q P I X L : Type} [Preorder Q] [Preorder P] {T : Tree X}
  {q : I → Q} {l : I → L} {b : Q}

/-- The singleton step. Here X is one tree, with no tags. -/
theorem split (base : RCC Q P) (one : RCC Q (P × Block.Node T)) (two : Split T)
    (p : I → P) (x : I → X) (big : Big q l b)
    (same : ∀ i j, l i = l j → x i = x j)
    (bad : ∀ i j, l i ≠ l j → Compatible (q i) (q j) → Compatible (p i) (p j) →
      x i ≠ x j ∧ Comp T (x i) (x j)) : False := by
  let J := {z : I × I × Q × P |
    z.2.2.1 ≤ q z.1 ∧ z.2.2.1 ≤ q z.2.1 ∧ z.2.2.2 ≤ p z.1 ∧
    z.2.2.2 ≤ p z.2.1 ∧ T.rel (x z.1) (x z.2.1) ∧ x z.1 ≠ x z.2.1}
  let a (j : J) := j.val.1
  let c (j : J) := j.val.2.1
  let f (j : J) := j.val.2.2.1
  let g (j : J) := j.val.2.2.2
  have growth : Big f (l ∘ a) b := by
    intro s sb small
    let K := {d : I × Q | l d.1 ∉ live f (l ∘ a) s ∧ d.2 ≤ s ∧ d.2 ≤ q d.1}
    let t := fun i : K => i.val.2
    have ts (i : K) : t i ≤ s := i.property.2.1
    have ti (i : K) : t i ≤ q i.val.1 := i.property.2.2
    have large : Big t (fun i : K => l i.val.1) s := by
      intro r rs cnt
      apply big r (rs.trans sb) ((small.union cnt).mono ?_)
      rintro _ ⟨i,⟨v,vr,vi⟩,rfl⟩
      by_cases e : l i ∈ live f (l ∘ a) s
      · exact Or.inl e
      exact Or.inr ⟨⟨(i,v),e,vr.trans rs,vi⟩,⟨v,vr,le_rfl⟩,rfl⟩
    obtain ⟨i,j,ne,⟨u,ui,uj⟩,⟨v,vi,vj⟩⟩ := base _ _ (fun i : K => p i.val.1) large
    obtain ⟨d,h|h⟩ := bad _ _ ne ⟨u,ui.trans (ti i),uj.trans (ti j)⟩ ⟨v,vi,vj⟩
    · exact i.property.1 ⟨⟨(i.val.1,j.val.1,u,v),ui.trans (ti i),uj.trans (ti j),vi,vj,h,d⟩,
        ⟨u,ui.trans (ts i),le_rfl⟩,rfl⟩
    exact j.property.1 ⟨⟨(j.val.1,i.val.1,u,v),uj.trans (ti j),ui.trans (ti i),vj,vi,h,d.symm⟩,
        ⟨u,ui.trans (ts i),le_rfl⟩,rfl⟩
  choose z xz off using fun j : J => two _ _ j.property.2.2.2.2.1 j.property.2.2.2.2.2
  obtain ⟨i,j,ne,⟨u,ui,uj⟩,⟨⟨v,w⟩,⟨vi,wi⟩,⟨vj,wj⟩⟩⟩ :=
    one _ _ (fun j : J => (g j,⟨z j⟩)) growth
  have main := bad (a i) (a j) ne
    ⟨u,ui.trans i.property.1,uj.trans j.property.1⟩
    ⟨v,vi.trans i.property.2.2.1,vj.trans j.property.2.2.1⟩
  rcases main.2 with h|h
  · apply off i (x (a j)) h main.1
      (below_common wi (T.trans (xz j) wj))
    by_cases e : l (a j) = l (c i)
    · exact Or.inl ((same _ _ e) ▸ T.refl _)
    exact (bad (a j) (c i) e
      ⟨u,uj.trans j.property.1,ui.trans i.property.2.1⟩
      ⟨v,vj.trans j.property.2.2.1,vi.trans i.property.2.2.2.1⟩).2
  · apply off j (x (a i)) h main.1.symm
      (below_common wj (T.trans (xz i) wi))
    by_cases e : l (a i) = l (c j)
    · exact Or.inl ((same _ _ e) ▸ T.refl _)
    exact (bad (a i) (c j) e
      ⟨u,ui.trans i.property.1,uj.trans j.property.2.1⟩
      ⟨v,vi.trans i.property.2.2.1,vj.trans j.property.2.2.2.1⟩).2

end
end Moore.Relative
