import Neutral.LongPlan
/-! Projections of the long countable-support order. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set
open CH (Cut)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

abbrev Run (L : Book θ) := ∀ i : Stage θ, Preorder (Next L i)

structure Law {P E : Type} (ord : Preorder P) (F : Preorder (P × Option E)) : Prop where
  base : ∀ {x y}, F.le x y → ord.le x.1 y.1
  empty : ∀ {x p}, ord.le x.1 p → F.le x (p,none)
  same : ∀ {p q}, ord.le p q → ∀ a, F.le (p,a) (q,a)

namespace Run
variable (W : Run L) {i j : Stage θ}

abbrev order (A : Set (Stage θ)) : Preorder (Plan L A) where
  le p q := ∀ i ∈ A, (W i).le (p.view i) (q.view i)
  le_refl p i _ := (W i).le_refl _
  le_trans p q r l h i m := (W i).le_trans _ _ _ (l i m) (h i m)

abbrev before (i : Stage θ) := order W (Iio i)
abbrev last := order W Set.univ
def Valid := ∀ i, @Law (Past L i) (L i) (before W i) (W i)

variable {W} (v : Valid W)

include v in
theorem high {A} (p : Plan L A) : (order W A).le p (Plan.blank L A) := by
  intro i s
  clear s
  apply (v i).empty
  change (before W i).le (p.cut i) ((Plan.blank L A).cut i)
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j h
    change j < i at h
    rw [Plan.earlier _ h,Plan.earlier _ h]
    exact (v j).empty (ih j h)

theorem cut_le {p q} (l : (last W).le p q) (i) :
    (before W i).le (p.cut i) (q.cut i) := by
  intro j m
  rw [Plan.earlier _ m,Plan.earlier _ m]
  exact l _ trivial

include v in
theorem splice_le (p : (Whole L)) (x : Next L i) (l : (W i).le x (p.view i)) :
    (last W).le (p.splice x) p := by
  suffices ∀ j, (W j).le ((p.splice x).view j) (p.view j) from fun j _ => this j
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases lt_trichotomy j i with a|rfl|a
    · rw [Plan.before_splice _ _ a,← p.earlier a]
      exact (v i).base l j a
    · rwa [Plan.at_splice]
    change (W j).le ((p.splice x).cut j,(p.splice x).val j) (p.cut j,p.val j)
    rw [Plan.after_splice _ _ a]
    apply (v j).same
    intro k h
    rw [Plan.earlier _ h,Plan.earlier _ h]
    exact ih _ h

def stepCut (v : Valid W) (i) : @Cut (Next L i) (Whole L) (W i) (last W) := by
  letI := last W
  letI := W i
  exact {
    send x := (Plan.blank L Set.univ).splice x
    proj p := p.view i
    mono _ _ l := l _ trivial
    lift p x l := ⟨_,splice_le v _ _ l,p.at_splice x⟩
    left := Plan.at_splice _
    le p x := by
      constructor
      · intro h
        have a := h i trivial
        rwa [Plan.at_splice] at a
      intro h
      suffices ∀ j, (W j).le (p.view j) (((Plan.blank L Set.univ).splice x).view j) from
        fun j _ => this j
      intro j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rcases lt_trichotomy j i with a|rfl|a
        · rw [Plan.before_splice _ _ a,← p.earlier a]
          exact (v i).base h j a
        · rwa [Plan.at_splice]
        change (W j).le (p.cut j,p.val j) (_,((Plan.blank L Set.univ).splice x).val j)
        rw [Plan.after_splice _ _ a]
        apply (v j).empty
        intro k m
        rw [Plan.earlier _ m,Plan.earlier _ m]
        exact ih _ m }

def initCut (v : Valid W) (i) : @Cut (Past L i) (Whole L) (before W i) (last W) := by
  letI := last W
  letI := before W i
  exact {
    send := Plan.send
    proj p := p.cut i
    mono _ _ l := cut_le l _
    left := Plan.restore
    lift p q l := by
      let x : Next L i := (q,p.val i)
      refine ⟨_,splice_le v p x ((v i).same l _),?_⟩
      exact congrArg Prod.fst (p.at_splice x)
    le p q := by
      constructor
      · intro h
        have l := cut_le h i
        rwa [Plan.restore] at l
      intro l
      suffices ∀ j, (W j).le (p.view j) (q.send.view j) from fun j _ => this j
      intro j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        by_cases a : j < i
        · rw [← p.earlier a]
          exact l j a
        change (W j).le (p.cut j,p.val j) (q.send.cut j,q.val j)
        rw [q.off a]
        apply (v j).empty
        intro k m
        rw [Plan.earlier _ m,Plan.earlier _ m]
        exact ih _ m }

end Run
end
end Neutral.Long
