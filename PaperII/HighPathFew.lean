import PaperII.HighPathFan

/-!
# Few rich predecessors over the prefix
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

variable {f : X → Node}

def column (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (f : X → Node) (x : Node) : Matrix P X Y :=
  fun i => val t (bond T W x (f i))

def Hot (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (U : Book P X) (f : X → Node) (ε : ℝ) : Family P Node :=
  fun q x => Yes U q (thick (column t T W f x) ε)

theorem fire (t : Traces P) (a : Max A p U) (w : Entries T W) (e : 0 < δ)
    (l : r.stem ≤ p) (m : Rich U (column t T W f x) δ r) :
    Survives T W r x := by
  apply (Neutral.Random.survives w).mp
  apply Value.regular
  intro s k
  obtain ⟨q,j,i,d,_⟩ := a.large (k.1.trans l) (m s k) s.stem le_rfl ∅ countable_empty
  have n : ∀ᶠ G in generic q,
      eval s.event G ⊓ val t (bond T W x (f i)) G ≠ ⊥ := by
    filter_upwards [d,s.view_eq j,s.pos.filter_mono (generic_mono j)] with G h y z
    rw [y] at h
    exact vol_pos.mp ((mul_pos e (vol_pos.mpr z)).trans h)
  obtain ⟨v,o,u⟩ := ((track s.event).inf (depicts t _).tracked).condition t n
  have b := (bond_iff w).mp (((depicts t _).at_iff v).mpr
    (u.mono fun _ h => h.le.trans inf_le_right))
  exact ⟨v,⟨o.trans j,u.mono fun _ h => h.le.trans inf_le_left⟩,(Neutral.Random.survives w).mpr b.1⟩

theorem separate (t : Traces P) (v : TreeLaw T) (w : Entries T W)
    (k : Far T r x y) (l : Far T r y x) (z : Node) :
    ∀ᶠ G in generic r.stem, (r.view G ⊓ val t (bond T W x z) G) ⊓
      (r.view G ⊓ val t (bond T W y z) G) = ⊥ := by
  let u := bond T W x z
  let d := bond T W y z
  have o : (u ⊓ d)ᶜ.atCond r := by
    intro a j m
    have g := ((bond_iff w).mp (show u.atCond a from m.1)).2.2
    have h := ((bond_iff w).mp (show d.atCond a from m.2)).2.2
    rcases le_total x.1 y.1 with b|b
    · exact k _ j (v.compare g h b)
    exact l _ j (v.compare h g b)
  filter_upwards [((((depicts t u).inf (depicts t d)).compl t).at_iff r).mp o,
    r.view_eq le_rfl] with G i j
  rw [j,← inf_inf_distrib_left]
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp i)

theorem scarce (t : Traces P) (a : Max A p U) (v : TreeLaw T) (w : Complete T W)
    (e : 0 < ε) (l : q ≤ p) : ¬ Large (Hot t T W U f ε) q := by
  intro b
  let B (r : Cond P Y) (x : Node) := Rich U (column t T W f x) (ε/2) r
  have d : Down B := fun _ _ _ m y s i => y s (i.trans m)
  obtain ⟨r,k,h⟩ := lifted (B := B) t d b (fun u i x y =>
    concentrate t a (F := column t T W f x) (fun _ => (depicts t _).tracked) e (i.trans l) y)
  obtain ⟨n,j⟩ := exists_nat_gt (2/ε)
  obtain ⟨s,m,S,o,g,z⟩ := fan (traces t Y) v w n h d
    (fun _ c _ x => fire t a w.entries (half_pos e) (c.1.trans (k.trans l)) x)
  let D (x : Node) := heavy (column t T W f x) (ε/2) s
  obtain ⟨u,i,y,⟨_,c⟩,_⟩ := a.together (m.1.trans (k.trans l)) S (F := D)
    (fun x b => g x b s le_rfl) s.stem le_rfl ∅ countable_empty
  have apart (x y' : S) : ∀ᶠ G in generic u, x.val ≠ y'.val →
      (s.view G ⊓ column t T W f x.val y G) ⊓
        (s.view G ⊓ column t T W f y'.val y G) = ⊥ := by
    by_cases l : x.val = y'.val
    · exact Eventually.of_forall fun _ h => (h l).elim
    exact ((separate t v w.entries (z _ x.property _ y'.property l)
      (z _ y'.property _ x.property (Ne.symm l)) (f y)).filter_mono
      (generic_mono i)).mono fun _ a _ => a
  obtain ⟨G,α,β,γ,η⟩ := ((s.view_eq i).and ((s.pos.filter_mono (generic_mono i)).and
    ((eventually_countable_forall.mpr (fun x : S => c _ x.property)).and
      (eventually_countable_forall.mpr (fun x => eventually_countable_forall.mpr (apart x)))))).exists
  let E (x : Node) := s.view G ⊓ column t T W f x y G
  have bound : (n:ℝ) * (ε/2 * vol (s.view G)) ≤ vol (s.view G) := by
    calc
      _ = ∑ _ ∈ S, ε/2 * vol (s.view G) := by rw [Finset.sum_const,nsmul_eq_mul,o]
      _ ≤ ∑ x ∈ S, vol (E x) := Finset.sum_le_sum fun x b => (γ ⟨x,b⟩).le
      _ = vol (⨆ x : S, E x.val) := (add_volume S E (fun x b y d => η ⟨x,b⟩ ⟨y,d⟩)).symm
      _ ≤ vol (s.view G) := vol_mono (iSup_le fun _ => inf_le_left)
  have d : 0 < vol (s.view G) := vol_pos.mpr (α.symm ▸ β)
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp j) d
  linarith only [bound,h]

theorem positive (t : Traces P) (h : ∀ᶠ G in generic q, 0 < cost t T W x y G) :
    ∃ r : Cond P Y, r.stem ≤ q ∧ (bond T W x y).atCond r := by
  obtain ⟨r,l,e⟩ := (depicts t (bond T W x y)).tracked.condition t (h.mono fun _ v => vol_pos.mp v)
  exact ⟨r,l,((depicts t _).at_iff r).mpr (e.mono fun _ u => u.le)⟩

theorem upstream (t : Traces P) (a : Max A p U) (v : TreeLaw T) (w : Entries T W)
    (l : q ≤ p) (r : Rare A p f) (x : Node) :
    ¬ Yes U q (fun u i => ∀ᶠ G in generic u, 0 < cost t T W (f i) x G) := by
  intro k
  let C (u : P) (i : X) := A u i ∧ ∀ᶠ G in generic u, 0 < cost t T W (f i) x G
  have d : Down C := fun _ _ _ m h => ⟨a.1 m h.1,h.2.filter_mono (generic_mono m)⟩
  have b : Large C q := (a.together l ({()} : Finset Unit) (F := fun _ u i =>
      ∀ᶠ G in generic u, 0 < cost t T W (f i) x G) (fun _ _ => k)).mono
    (fun _ _ _ h => ⟨h.1,h.2 () (by simp)⟩)
  let B (s : Cond P Y) (y : Node) := Rel T s y x
  obtain ⟨s,_,z⟩ := lifted (B := B) t (fun _ _ _ g j => Value.down _ g j)
    (b.image t d (r.mono l fun _ _ h => h.1)) (by
      rintro u _ _ ⟨i,h,rfl⟩
      obtain ⟨s,m,y⟩ := positive t h.2
      exact ⟨s,m,((bond_iff w).mp y).2.2⟩)
  exact z.no_height (traces t Y) (fun _ _ _ g j => Value.down _ g j) x.1
    (fun _ _ _ y => v.mono y) (fun _ _ _ _ i j => v.unique i j)

end Rain

end
end PaperII.HighPath
