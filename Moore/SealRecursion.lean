import Moore.SealStep

/-!
# Transfinite assembly of the binary layers

Each operation only sees a grid truncated strictly below its index.
An induction proves that its history is coherent and countable.
-/

namespace Moore.PathFamily.Seal
open Branches Set
open scoped Classical
noncomputable section

variable (e : Code) (D : Level → Set Level)

def pick (δ : Level) (F : Grid) : Row :=
  Classical.epsilon (Rule e (D δ) δ F)

def grid : Grid :=
  WellFounded.fix wellFounded_lt fun δ f =>
    pick e D δ (fun i => if h : i < δ then f i h else fun _ => ∅)

theorem unfold_grid (δ : Level) :
    ∃ F, (∀ i < δ, F i = grid e D i) ∧ grid e D δ = pick e D δ F := by
  refine ⟨fun i => if i < δ then grid e D i else fun _ => ∅,fun _ h => by simp [h],?_⟩
  conv => lhs; unfold grid; rw [WellFounded.fix_eq]
  rfl

variable {e D} {G : Grid} {δ : Level}

theorem history (h : ∀ i < δ, Rule e (D i) i G (G i)) (p : Path) :
    History δ (line G p) where
  root := fun l => ((h _ l).top p).root rfl
  count := fun i l => ((h i l).top p).count
  ht := fun i l => ((h i l).top p).ht
  proj := fun i j l k => ((h j k).top p).proj i l

theorem valid (e : Code) (D : Level → Set Level) (δ : Level) :
    Rule e (D δ) δ (grid e D) (grid e D δ) := by
  refine wellFounded_lt.induction (C := fun i : Level => Rule e (D i) i (grid e D) (grid e D i)) δ ?_
  intro δ ih
  obtain ⟨F,eq,recEq⟩ := unfold_grid e D δ
  have good : ∀ i < δ, Rule e (D i) i F (F i) := by
    intro i hi
    rw [eq i hi]
    exact (ih i hi).congr fun j hj => (eq j (hj.trans hi)).symm
  have ok : Rule e (D δ) δ F (pick e D δ F) :=
    Classical.epsilon_spec (Rule.exists_row e (D δ) (history good))
  rw [recEq]
  exact ok.congr eq

theorem realize (s : Seg Bool) : seg (pad s) s.1 = s := by
  rcases s with ⟨i,f⟩
  have eq : (fun j : Iio i => pad ⟨i,f⟩ j) = f := by
    funext j
    have l : j.val < i := j.property
    simp [pad,l]
  exact congrArg (Sigma.mk i) eq

variable (R : ∀ δ, Rule e (D δ) δ G (G δ))
include R

theorem level_at (s : Seg Bool) : Top s.1 (line G (pad s)) (G s.1 s) := by
  have h := (R s.1).top (pad s)
  rw [realize] at h
  exact h

def assembled (R : ∀ δ, Rule e (D δ) δ G (G δ)) : Layers where
  level s := G s.1 s
  small s := (level_at R s).count
  height s := (level_at R s).ht
  root p := ((R _).top p).root rfl
  coherent := by
    intro p i j le x
    rcases le.eq_or_lt with rfl|lt
    · constructor
      · exact fun m => ⟨((R i).top p).ht x m,x,m,Initial.refl _⟩
      rintro ⟨e,y,m,h⟩
      have k := ((R i).top p).ht y m
      exact (h.unique (Initial.refl _) (e.trans k.symm)).symm ▸ m
    exact ((R j).top p).proj i lt x
  prolific p i j h := ((R j).top p).split i h

end
end Moore.PathFamily.Seal

