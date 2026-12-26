import PaperII.HighPathMute

/-!
# Finite sheets with common root and separated remaining charges
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

abbrev Sheet := Finset Chip
variable {L D E : Sheet} {B : Family P Sheet}

def Covers (L : Sheet) (f : I → Sheet → Chip) (J : Finset I) (u : Sheet) :=
  L ⊆ u ∧ (∀ i ∈ J, f i u ∈ u) ∧ ∀ z ∈ u, z ∉ L → ∃ i ∈ J, f i u = z

def Fits (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) (ε : ℝ)
    (q : P) (D E : Sheet) :=
  ∀ u ∈ D, u ∉ E → ∀ v ∈ E, u.1 ≠ v.1 ∧ (numberNodes v.1 < numberNodes u.1 ∨
    ∀ᶠ G in generic q, vol (val t (bond T W u.1 v.1) G ⊔ val t (bond T W v.1 u.1) G) < ε)

theorem sheets (t : Traces P) (v : TreeLaw T) (w : Complete T W) (e : 0 < ε)
    (f : I → Sheet → Chip) (J : Finset I) (h : Large B p) (d : Down B)
    (c : ∀ q ≤ p, ∀ D, B q D → Covers L f J D) :
    ∃ q ≤ p, ∃ D E, D ≠ E ∧ B q D ∧ B q E ∧ Fits t T W ε q D E ∧ Fits t T W ε q E D := by
  induction J using Finset.strongInductionOn generalizing L B p with
  | _ J ih =>
    by_cases r : ∀ i ∈ J, Rare B p (fun x => (f i x).1)
    · obtain ⟨q,k,D,E,n,b,a,y,z⟩ := pair t v w e h d
        (fun i x => (f i x).1) J r (L.image Prod.fst)
      have m := c q k D b
      have u := c q k E a
      refine ⟨q,k,D,E,n,b,a,?_,?_⟩
      · intro x mem away t o
        obtain ⟨i,g,rfl⟩ := m.2.2 _ mem (fun h => away (u.1 h))
        by_cases l : t ∈ L
        · have b := y i g t.1 (Finset.mem_image_of_mem _ l)
          exact ⟨fun e => b.ne (congrArg numberNodes e.symm),.inl b⟩
        obtain ⟨j,k,rfl⟩ := u.2.2 _ o l
        have q := z i g j k
        exact ⟨fun e => q.1.ne (congrArg numberNodes e),.inr q.2⟩
      intro x mem away t o
      obtain ⟨i,g,rfl⟩ := u.2.2 _ mem (fun h => away (m.1 h))
      have b : numberNodes t.1 < numberNodes (f i E).1 := by
        by_cases l : t ∈ L
        · exact (y i g t.1 (Finset.mem_image_of_mem _ l)).trans (z i g i g).1
        obtain ⟨j,k,rfl⟩ := m.2.2 _ o l
        exact (z j k i g).1
      exact ⟨fun e => b.ne (congrArg numberNodes e.symm),.inl b⟩
    unfold Rare at r
    push Not at r
    obtain ⟨i,m,q,l,x,o⟩ := r
    let A (z : ℕ × ℕ) : Family P Sheet := fun q D => B q D ∧ f i D = (x,z)
    have ad (z) : Down (A z) := fun _ _ _ l e => ⟨d l e.1,e.2⟩
    obtain ⟨s,g,z,a⟩ := o.part t ad
      (fun r _ D y => ⟨r,le_rfl,(f i D).2,y.1,Prod.ext y.2 rfl⟩)
    have y (r) (j : r ≤ s) (D) (b : A z r D) : Covers (insert (x,z) L) f (J.erase i) D := by
      have y := c r (j.trans (g.trans l)) D b.1
      refine ⟨Finset.insert_subset (b.2 ▸ y.2.1 _ m) y.1,
        fun j k => y.2.1 _ (Finset.mem_of_mem_erase k),?_⟩
      intro u e n
      obtain ⟨j,o,rfl⟩ := y.2.2 _ e (fun l => n (Finset.mem_insert_of_mem l))
      exact ⟨j,Finset.mem_erase.mpr ⟨fun h => n (by rw [h,b.2]; exact Finset.mem_insert_self ..),o⟩,rfl⟩
    obtain ⟨u,k,D,E,n,b,c,g',e⟩ := ih _ (Finset.erase_ssubset m) a (ad z) y
    exact ⟨u,k.trans (g.trans l),D,E,n,b.1,c.1,g',e⟩

theorem equal_size (t : Traces P) (v : TreeLaw T) (w : Complete T W) (e : 0 < ε)
    (h : Large B p) (d : Down B) (n : ℕ) (s : ∀ q ≤ p, ∀ D, B q D → D.card = n) :
    ∃ q ≤ p, ∃ D E, D ≠ E ∧ B q D ∧ B q E ∧ Fits t T W ε q D E ∧ Fits t T W ε q E D := by
  let f (i : Fin n) (D : Sheet) := if k : D.card = n then
      ((Finset.equivFinOfCardEq k).symm i).val else ((Syntax.firstLimit,Syntax.firstLimit),0,0)
  apply sheets t v w e (L := ∅) f Finset.univ h d
  intro q l D a
  have k := s q l D a
  simp only [Covers,f,dite_eq_left k]
  refine ⟨Finset.empty_subset _,fun _ _ => Subtype.property _,?_⟩
  intro u i _
  exact ⟨Finset.equivFinOfCardEq k ⟨u,i⟩,Finset.mem_univ _,by rw [Equiv.symm_apply_apply]⟩

end Rain

end
end PaperII.HighPath
