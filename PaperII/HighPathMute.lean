import PaperII.HighPathFew

/-!
# Choosing two separated finite families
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
abbrev Chip := Neutral.Random.Entry Node
variable {f : X → Node} {J : Finset I}

theorem no_low (t : Traces P) (b : Large A p) (d : Down A)
    (r : Rare A p f) (x : Node) (l : ∀ q ≤ p, ∀ i, A q i →
      numberNodes (f i) ≤ numberNodes x) : False := by
  have m := b.image t d r
  have c := (segment_countable (numberNodes x)).preimage numberNodes.injective
  obtain ⟨q,k,_,⟨i,e,rfl⟩,n⟩ := m p le_rfl _ c
  exact n (l q k i e)

def costly (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) (ε : ℝ)
    (x : Node) (f : X → Node) : Family P X :=
  fun q i => ∀ᶠ G in generic q, ε ≤ cost t T W x (f i) G

def quiet (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) (ε : ℝ)
    (x : Node) (f : X → Node) : Family P X :=
  fun q i => numberNodes x < numberNodes (f i) ∧ ∀ᶠ G in generic q,
    vol (val t (bond T W x (f i)) G ⊔ val t (bond T W (f i) x) G) < ε

theorem quiet_down (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y)) (ε : ℝ)
    (x : Node) (f : X → Node) : Down (quiet t T W ε x f) :=
  fun _ _ _ l e => ⟨e.1,e.2.filter_mono (generic_mono l)⟩

theorem quiet_yes (t : Traces P) (a : Max A p U) (v : TreeLaw T) (w : Entries T W)
    (l : q ≤ p) (r : Rare A p f)
    (k : ∀ b ≤ q, ¬ Hot t T W U f ε b x) : Yes U q (quiet t T W ε x f) := by
  apply accepted a l (quiet_down ..)
  intro o h
  let L : Family P X := fun _ i => numberNodes (f i) ≤ numberNodes x
  let B : Family P X := fun u i => ∀ᶠ G in generic u, 0 < cost t T W (f i) x G
  let C := costly t T W ε x f
  have d : Down L := fun _ _ _ _ g => g
  have m : Down B := fun _ _ _ i g => g.filter_mono (generic_mono i)
  have n : Down C := fun _ _ _ i g => g.filter_mono (generic_mono i)
  obtain ⟨u,i,e|e⟩ := a.decide (h.trans l) d
  · have z := a.together (i.trans (h.trans l)) ({()} : Finset Unit) (F := fun _ => L)
      (fun _ _ => e)
    exact (no_low t z
      (fun _ _ _ j k => ⟨a.1 j k.1,fun s b => d j (k.2 s b)⟩)
      (r.mono (i.trans (h.trans l)) fun _ _ g => g.1) x
      (fun _ _ _ g => g.2 () (by simp))).elim
  obtain ⟨y,j,b|b⟩ := a.decide (i.trans (h.trans l)) m
  · exact (upstream t a v w (j.trans (i.trans (h.trans l))) r x b).elim
  obtain ⟨z,g,c|c⟩ := a.decide (j.trans (i.trans (h.trans l))) n
  · exact (k z (g.trans (j.trans (i.trans h))) c).elim
  have cb : Yes U z (fun s i => No B s i ∧ No C s i) := by
    apply a.and (Finset.univ : Finset Bool)
      (F := fun j => if j then No B else No C)
      (by rintro (_|_) _; exact c; exact a.lower b g) le_rfl
    · exact fun _ _ _ i m => ⟨no_down B i m.1,no_down C i m.2⟩
    exact fun _ _ _ _ f => ⟨f true (by simp),f false (by simp)⟩
  refine ⟨z,g.trans (j.trans i),?_⟩
  apply a.and (Finset.univ : Finset Bool)
    (F := fun j => if j then No L else fun s i => No B s i ∧ No C s i)
    (by rintro (_|_) _; exact cb; exact a.lower e (g.trans j)) le_rfl (quiet_down ..)
  intro s _ y _ u
  have hl : No L s y := u true (by simp)
  have hc : No B s y ∧ No C s y := u false (by simp)
  refine ⟨lt_of_not_ge (hl s le_rfl),?_⟩
  have yb := ((depicts t (bond T W (f y) x)).tracked.gt 0).reject hc.1
  have yc : ∀ᶠ G in generic s, cost t T W x (f y) G < ε := by
    have n := ((depicts t (bond T W x (f y))).tracked.lt ε).neg.reject
      (p := s) (fun r l z => hc.2 r l (z.mono fun _ g => le_of_not_gt g))
    exact n.mono fun _ z => not_not.mp z
  filter_upwards [yb,yc] with G a d
  exact (vol_union _ _).trans_lt ((add_le_of_nonpos_right (le_of_not_gt a)).trans_lt d)

theorem escape {B : I → Family P X} (t : Traces P) (h : Large A p) (d : Down A)
    (J : Finset I) (w : ∀ i, Down (B i))
    (n : ∀ q ≤ p, ∀ i ∈ J, ¬Large (fun r x => A r x ∧ B i r x) q) :
    ∃ q ≤ p, Large (fun r x => A r x ∧ ∀ i ∈ J, No (B i) r x) q := by
  refine (h.cut (B := fun r x => ∃ i : J, B i.val r x) d ?_).imp (fun q m => ?_)
  swap
  · exact ⟨m.1,m.2.mono (fun _ _ _ h =>
      ⟨h.1,fun i k r l u => h.2 r l ⟨⟨i,k⟩,u⟩⟩)⟩
  · intro b
    let C (i : J) := fun r x => A r x ∧ B i.val r x
    obtain ⟨q,k,i,m⟩ := b.part t (B := C) (fun i _ _ _ h z => ⟨d h z.1,w _ h z.2⟩)
      (by rintro r _ x ⟨a,i,y⟩; exact ⟨r,le_rfl,i,a,y⟩)
    exact n q k i.val i.property m

theorem pair (t : Traces P) (v : TreeLaw T) (w : Complete T W) (e : 0 < ε)
    (h : Large A p) (d : Down A) (f : I → X → Node) (J : Finset I)
    (r : ∀ i ∈ J, Rare A p (f i)) (L : Finset Node) :
    ∃ q ≤ p, ∃ x y, x ≠ y ∧ A q x ∧ A q y ∧
      (∀ i ∈ J, ∀ z ∈ L, numberNodes z < numberNodes (f i x)) ∧
        ∀ i ∈ J, ∀ j ∈ J, quiet t T W ε (f i x) (f j) q y := by
  obtain ⟨U,a⟩ := Judge.build d h
  let B (j : I × Node) : Family P X :=
    fun _ x => numberNodes (f j.1 x) ≤ numberNodes j.2
  have bd (j) : Down (B j) := fun _ _ _ _ z => z
  obtain ⟨q,k,b⟩ := escape t h d (J ×ˢ L) bd (by
    intro q k j m z
    exact no_low t z (fun _ _ _ l g => ⟨d l g.1,g.2⟩)
      ((r _ (Finset.mem_product.mp m).1).mono k fun _ _ g => g.1) j.2 (fun _ _ _ g => g.2))
  let C (j : I × I) : Family P X :=
    fun r x => Hot t T W U (f j.2) ε r (f j.1 x)
  have cd (j) : Down (C j) := fun _ _ _ l z => a.lower z l
  have ad : Down (fun r x => A r x ∧ ∀ i ∈ J ×ˢ L, No (B i) r x) :=
    fun _ _ _ l z => ⟨d l z.1,fun i g => no_down _ l (z.2 i g)⟩
  obtain ⟨u,g,c⟩ := escape t b ad (J ×ˢ J) cd (by
    intro u l j n m
    have o := m.image t (fun _ _ _ l z => ⟨ad l z.1,cd _ l z.2⟩)
      ((r _ (Finset.mem_product.mp n).1).mono (l.trans k) fun _ _ z => z.1.1)
    apply scarce (f := f j.2) t a v w e (l.trans k)
    exact o.mono (by rintro _ _ _ ⟨x,y,rfl⟩; exact y.2))
  obtain ⟨s,m,x,⟨⟨z,o⟩,n⟩,_⟩ := c u le_rfl ∅ countable_empty
  have l := m.trans (g.trans k)
  let D (j : I × I) := quiet t T W ε (f j.1 x) (f j.2)
  have yes (j) (k : j ∈ J ×ˢ J) : Yes U s (D j) :=
    quiet_yes t a v w.entries l (r _ (Finset.mem_product.mp k).2) (n j k)
  obtain ⟨u',i,y,⟨b,y'⟩,o'⟩ := a.together l (J ×ˢ J) yes s le_rfl {x} (countable_singleton _)
  exact ⟨u',i.trans l,x,y,fun m => o' m.symm,d i z,b,
    fun j g v m => lt_of_not_ge (o (j,v) (Finset.mem_product.mpr ⟨g,m⟩) s le_rfl),
    fun j g k m => y' (j,k) (Finset.mem_product.mpr ⟨g,m⟩)⟩

end Rain

end
end PaperII.HighPath
