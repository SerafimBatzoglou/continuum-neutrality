import PaperII.HighPathFinVol

/-!
# Large tests concentrate on a positive piece

The book of accepted tests plays the role of a uniform
ultrafilter. This argument uses only finitely many votes at a time.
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

theorem accepted (h : Max A p U) (_l : q ≤ p) {B : Family P X} (d : Down B)
    (a : ∀ r ≤ q, ∃ s ≤ r, Yes U s B) : Yes U q B := by
  by_contra n
  obtain ⟨F,b,r,k,m,w,y⟩ := h.test q d n
  obtain ⟨v,o,S,c,z⟩ := bounded y
  -- Reapply the dense hypothesis below the exceptional cone.
  obtain ⟨t,j,f⟩ := a v (o.trans m)
  have x := h.2.prop.2 (insert (t,B) F) (by
    intro d v
    rcases Finset.mem_insert.mp v with rfl|c
    · exact f
    exact b c) t (j.trans (o.trans k)) (by
      intro d u
      rcases Finset.mem_insert.mp u with rfl|c
      · exact le_rfl
      exact j.trans (o.trans (w d c)))
  obtain ⟨v',n,i,h,a⟩ := x t le_rfl S c
  exact a (z _ (n.trans j) i ⟨⟨h.1,fun d w => h.2 _ (Finset.mem_insert_of_mem w)⟩,
    h.2 _ (Finset.mem_insert_self ..)⟩)

abbrev Matrix (P X Y : Type) := X → Point P → Neutral.Random.Event Y

variable {F : Matrix P X Y}

def thick (F : Matrix P X Y) (ε : ℝ) : Family P X :=
  fun q i => ∀ᶠ G in generic q, ε ≤ vol (F i G)

def heavy (F : Matrix P X Y) (δ : ℝ) (r : Cond P Y) : Family P X :=
  fun q i => ∀ᶠ G in generic q, δ * vol (r.view G) < vol (r.view G ⊓ F i G)

def thin (F : Matrix P X Y) (δ : ℝ) (r : Cond P Y) : Family P X :=
  fun q i => ∀ᶠ G in generic q, vol (r.view G ⊓ F i G) ≤ δ * vol (r.view G)

def Rich (U : Book P X) (F : Matrix P X Y) (δ : ℝ) (r : Cond P Y) :=
  ∀ s ≤ r, Yes U s.stem (heavy F δ s)

theorem heavy_down (F : Matrix P X Y) (δ : ℝ) (r : Cond P Y) : Down (heavy F δ r) :=
  fun _ _ _ l h => h.filter_mono (generic_mono l)

theorem thin_down (F : Matrix P X Y) (δ : ℝ) (r : Cond P Y) : Down (thin F δ r) :=
  fun _ _ _ l h => h.filter_mono (generic_mono l)

theorem thin_everywhere (h : Max A p U) (l : q ≤ p) (a : Yes U r.stem (thin F δ r)) :
    Yes U q (thin F δ r) := by
  apply accepted h l (thin_down ..)
  intro s k
  by_cases e : Compatible s r.stem
  · obtain ⟨v,b,c⟩ := e
    exact ⟨v,b,h.lower a c⟩
  refine ⟨s,le_rfl,h.and (∅ : Finset Unit) (F := fun _ => A) (q := s)
    (by simp) le_rfl (thin_down ..) ?_⟩
  intro v j i _ _
  filter_upwards [base v] with G x
  have z : r.stem ∉ G := by
    intro m
    obtain ⟨w,_,y,u⟩ := x.dir x.mem m
    exact e ⟨w,y.trans j,u⟩
  simp [Cond.view,z]

theorem low_refinement (h : Max A p U) (f : ∀ i, Track (F i)) (e : 0 < δ)
    (l : r.stem ≤ p) (n : ¬ Rich U F δ r) :
    ∃ s ≤ r, Yes U s.stem (thin F δ s) := by
  unfold Rich at n
  push Not at n
  obtain ⟨s,k,a⟩ := n
  have b : ¬ ∀ q ≤ s.stem, ∃ v ≤ q, Yes U v (heavy F δ s) :=
    fun w => a (accepted h (k.1.trans l) (heavy_down ..) w)
  push Not at b
  obtain ⟨v,i,z⟩ := b
  obtain ⟨w,j,c|c⟩ := h.decide (i.trans (k.1.trans l)) (heavy_down F δ s)
  · exact (z w j c).elim
  let m := s.shift (j.trans i)
  refine ⟨m,(Cond.shift_le _).trans k,h.mono c (thin_down ..) ?_⟩
  intro u d x no
  filter_upwards [s.view_eq (d.trans (j.trans i)),m.view_eq d,
    (weighted s.seen (s.seen.inf (f x)) e).reject no] with G α β γ
  exact (show m.view G = s.view G from β.trans α.symm).symm ▸ le_of_not_gt γ

theorem concentrate (t : Traces P) (h : Max A p U) (f : ∀ i, Track (F i)) (e : 0 < ε)
    (l : q ≤ p) (a : Yes U q (thick F ε)) :
    ∃ r : Cond P Y, r.stem ≤ q ∧ Rich U F (ε/2) r := by
  by_contra! no
  let D := {r : Cond P Y | r.stem ≤ q ∧ Yes U r.stem (thin F (ε/2) r)}
  obtain ⟨B,b,k,w⟩ := antichain D
  have each (r : Cond P Y) (d : r.stem ≤ q) : ∃ y ∈ B, Compatible r y := by
    obtain ⟨s,o,u⟩ := low_refinement h f (half_pos e) (d.trans l) (no r d)
    obtain ⟨y,z,m,i,j⟩ := w s ⟨o.1.trans d,u⟩
    exact ⟨y,z,m,i.trans o,j⟩
  obtain ⟨v,d,s,c⟩ := full t q B each (half_pos e)
  let H (j : B) := thin F (ε/2) j.val
  have y : Yes U v (fun r x => ∀ j ∈ s, H j r x) := by
    apply h.and s (F := H) (fun j _ => thin_everywhere h (d.trans l) (b j.property).2) le_rfl
    · exact fun _ _ _ g n j m => thin_down _ _ _ g (n j m)
    exact fun _ _ _ _ m => m
  have m : Yes U v (fun r x => thick F ε r x ∧ ∀ j ∈ s, H j r x) := by
    apply h.and (Finset.univ : Finset Bool)
      (F := fun j => if j then thick F ε else fun r x => ∀ j ∈ s, H j r x)
      (by rintro (_|_) _; exact y; exact h.lower a d) le_rfl
    · exact fun _ _ _ g n => ⟨n.1.filter_mono (generic_mono g),fun j b =>
        thin_down _ _ _ g (n.2 j b)⟩
    exact fun _ _ _ _ f => ⟨f true (by simp),f false (by simp)⟩
  obtain ⟨u,j,i,⟨a',m'⟩,_⟩ := h.large (d.trans l) m v le_rfl ∅ countable_empty
  have apart (x y : s) : ∀ᶠ G in generic u, x.val ≠ y.val →
      x.val.val.view G ⊓ y.val.val.view G = ⊥ := by
    by_cases z : x.val = y.val
    · exact Eventually.of_forall fun _ g => (g z).elim
    exact (Cond.apart t (k x.val.property y.val.property (fun f => z (Subtype.ext f))) _).mono
      fun _ g _ => g
  obtain ⟨G,α,β,γ,η⟩ := (a'.and ((c.filter_mono (generic_mono j)).and
    ((eventually_countable_forall.mpr (fun x : s => m' x.val x.property)).and
      (eventually_countable_forall.mpr (fun x => eventually_countable_forall.mpr (apart x)))))).exists
  have z := portion s (fun j : B => j.val.view G)
    (fun x g y o => η ⟨x,g⟩ ⟨y,o⟩) (half_pos e).le (F i G) (fun x g => γ ⟨x,g⟩)
  linarith only [α,β,z]

end Rain

end
end PaperII.HighPath
