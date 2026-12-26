import Moore.SealReflection

/-!
# Diamond gives all the independent layers

For a synchronized antichain s, let A consist of tuples having
no strict extension in s. If x is not already in A, any strict
extension from s is in A. Reflect one such extension for each x,
and use the guessed row to bound every height from s.
-/

namespace Moore.PathFamily
open Branches Set
open scoped Classical
noncomputable section

namespace Seal

variable {e : Code} {D : Level → Set Level} {G : Grid} {δ : Level}
    {n : ℕ} {p : Fin n → Path} {s : Set (Fin n → N)}

def avoids (s : Set (Fin n → N)) : Set (Fin n → N) :=
  {x | ¬∃ y ∈ s, ∀ j, Strict (x j) (y j)}

theorem witnesses (pos : 0 < n) (anti : s.Pairwise (fun x y => ¬∀ j, Strict (x j) (y j))) :
    ∃ w : (Fin n → N) → (Fin n → N), ∀ x,
      w x ∈ avoids s ∧ (∀ j, Initial (x j) (w x j)) ∧ (w x = x ∨ w x ∈ s) := by
  have good (y) (hy : y ∈ s) : y ∈ avoids s := by
    rintro ⟨z,hz,l⟩
    have ne : y ≠ z := fun eq => (l ⟨0,pos⟩).2.ne (congrArg (fun a => (a ⟨0,pos⟩).1) eq)
    exact anti hy hz ne l
  have ex (x) : ∃ y, y ∈ avoids s ∧ (∀ j, Initial (x j) (y j)) ∧ (y = x ∨ y ∈ s) := by
    by_cases m : x ∈ avoids s
    · exact ⟨x,m,fun _ => Initial.refl _,Or.inl rfl⟩
    obtain ⟨y,hy,l⟩ := not_not.mp (show ¬¬∃ y ∈ s, ∀ j, Strict (x j) (y j) from m)
    exact ⟨y,good y hy,fun j => (l j).1,Or.inr hy⟩
  exact Classical.axiomOfChoice ex

theorem seal_avoids (R : ∀ δ, Rule e (D δ) δ G (G δ))
    (diamond : ∀ X, IsStationary {i | D i = X ∩ Iio i})
    (pos : 0 < n) (inj : Function.Injective p)
    (sync : ∀ z ∈ s, (assembled R).synchronized p z)
    (anti : s.Pairwise (fun x y => ¬∀ j, Strict (x j) (y j))) :
    ∃ δ, Covers δ (fun j => line G (p j)) (avoids s)
      (fun j => G δ (seg (p j) δ)) := by
  obtain ⟨w,hw⟩ := witnesses pos anti
  obtain ⟨δ,guess,l,dist,arity,bits,bound⟩ :=
    reflect_extension R pos inj w (diamond (e '' payload p (avoids s)))
  change D δ = e '' payload p (avoids s) ∩ Iio δ at guess
  have d : Dense δ (fun j => line G (p j)) (e.family (D δ) n) := by
    intro x hx
    obtain ⟨m,init,eq⟩ := hw x
    obtain ⟨c,ht⟩ := bound x hx
    refine ⟨w x,(Code.read_A guess _).mpr ⟨m,c⟩,fun j => ⟨?_,init j⟩⟩
    rcases eq with eq|ms
    · rw [eq]
      exact hx j
    obtain ⟨i,mi⟩ := sync _ ms
    have height : (w x j).1 = i := ((R i).top (p j)).ht _ (mi j)
    exact ⟨i,height.symm.trans_lt (ht j),mi j⟩
  have cover := (R δ).guessed guess arity bits l dist d
  refine ⟨δ,?_⟩
  intro y hy
  obtain ⟨z,m,k⟩ := cover y hy
  exact ⟨z,((Code.read_A guess _).mp m).1,k⟩

theorem independent (R : ∀ δ, Rule e (D δ) δ G (G δ))
    (diamond : ∀ X, IsStationary {i | D i = X ∩ Iio i}) :
    (assembled R).Independent := by
  intro n pos p inj s sync anti
  obtain ⟨δ,c⟩ := seal_avoids R diamond pos inj sync anti
  apply (earlier_count R p δ).mono
  intro x hx
  obtain ⟨i,mi⟩ := sync x hx
  rcases lt_or_ge i δ with lt|le
  · exact fun j => ⟨i,lt,mi j⟩
  have ht (j) : (x j).1 = i := ((R i).top (p j)).ht _ (mi j)
  have below (j) : δ ≤ (x j).1 := le.trans_eq (ht j).symm
  let y := fun j => part (x j) δ (below j)
  have proj (j) : Initial (y j) (x j) := part_initial _ _ _
  have my (j) : y j ∈ G δ (seg (p j) δ) :=
    ((assembled R).coherent (p j) _ _ le _).mpr ⟨rfl,x j,mi j,proj j⟩
  obtain ⟨z,m,k⟩ := c y my
  exfalso
  apply m
  refine ⟨x,hx,fun j => ⟨(k j).2.trans (proj j),?_⟩⟩
  have h := history (δ := δ) (fun i _ => R i) (p j)
  exact (h.before (k j).1).trans_le (below j)

end Seal

theorem binaryLayerTheorem : BinaryLayerTheorem := by
  intro d
  obtain ⟨e⟩ := Seal.codes d
  obtain ⟨D,h⟩ := d
  exact ⟨_,Seal.independent (Seal.valid e D) h⟩

end
end Moore.PathFamily
