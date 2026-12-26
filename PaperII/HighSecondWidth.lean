import PaperII.HighSecondStart

/-! # Counting labels for the high iteration in the original ground -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Continuum.Iteration.ListName (prod)

theorem countSets (inf : ℵ₀ ≤ κ) (pow : κ ^ ℵ₀ ≤ κ) (sz : #X ≤ κ) :
    #{s : Set X // #s ≤ ℵ₀} ≤ κ :=
  (mk_bounded_set_le _ _).trans ((power_le_power_right (max_le sz inf)).trans pow)

theorem smallSum (inf : ℵ₀ ≤ κ) (sx : #X ≤ κ) (sy : #Y ≤ κ) : #(X ⊕ Y) ≤ κ := by
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_add sx sy).trans_eq (add_eq_left inf le_rfl)

theorem countFin (inf : ℵ₀ ≤ κ) (sz : #X ≤ κ) : #(Finset X) ≤ κ :=
  (mk_le_of_surjective List.toFinset_surjective).trans ((mk_list_le_max _).trans (max_le inf sz))

theorem twigWidth : #Twig ≤ 𝔠 := by
  let f (x : Twig) := ((x.len,⟨(fun i => (i,x.val i)) '' Iio x.len,
    le_aleph0_iff_set_countable.mpr ((initial_countable _).image _)⟩) :
    Level × {s : Set (Level × ℕ) // #s ≤ ℵ₀})
  have inj : Function.Injective f := by
    intro x y e
    have l : x.len = y.len := congrArg Prod.fst e
    refine Twig.Same.eq ⟨l.le,?_⟩ l.ge
    intro i hi
    have m : (i,x.val i) ∈ (f y).2.val := by
      rw [← e]
      exact ⟨i,hi,rfl⟩
    obtain ⟨j,_,h⟩ := m
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    exact eq.symm
  have b := level_card.le.trans aleph_one_le_continuum
  have a : ℵ₀ ≤ (𝔠 : Cardinal.{0}) := aleph0_lt_continuum.le
  exact (mk_le_of_injective inj).trans (prod a b (countSets a continuum_power_aleph0.le
    (prod a b (mk_nat.le.trans a))))

theorem markWidth : #Mark ≤ 𝔠 := by
  let f : Mark → Option (Twig × Option ℕ)
    | .bit => none
    | .branch x => some (x,none)
    | .paint x n => some (x,some n)
  have inj : Function.Injective f := by
    intro x y
    cases x <;> cases y <;> simp [f]
  have inf : ℵ₀ ≤ (𝔠 : Cardinal.{0}) := aleph0_lt_continuum.le
  have opt {W : Type} (h : #W ≤ 𝔠) : #(Option W) ≤ 𝔠 := by
    rw [mk_option]
    exact (add_le_add_left h 1).trans_eq (add_eq_left inf (one_le_aleph0.trans inf))
  exact (mk_le_of_injective inj).trans (opt (prod inf twigWidth (opt (mk_nat.le.trans inf))))

theorem boolWidth (inf : ℵ₀ ≤ κ) : #Bool ≤ κ := (mk_le_aleph0_iff.mpr inferInstance).trans inf

theorem boardWidth (sc : 𝔠 ≤ κ) (sx : #X ≤ κ) : #(Board X) ≤ κ := by
  have inf := aleph0_lt_continuum.le.trans sc
  have inj : Function.Injective (@Packet.data X Mark Mark.link) := by
    intro p q e
    exact le_antisymm (show q.data ⊆ p.data by rw [e]) (show p.data ⊆ q.data by rw [e])
  exact (mk_le_of_injective inj).trans (countFin inf
    (prod inf sx (prod inf (boolWidth inf) (markWidth.trans sc))))

def Prep.active (p : Prep X Y) := {i | first < (p.tree i).len}

theorem Prep.off {p : Prep X Y} {i : X × Bool} (m : i ∉ p.active) :
    p.tree i = Twig.root :=
  ((Twig.root_same _).eq (le_of_not_gt m)).symm

theorem prepWidth (sc : 𝔠 ≤ κ) (pow : κ ^ ℵ₀ ≤ κ) (sx : #X ≤ κ)
    (sy : #Y ≤ κ) : #(Prep X Y) ≤ κ := by
  let f (p : Prep X Y) := ((p.aux,⟨(fun i => (i,p.tree i)) '' p.active,
    le_aleph0_iff_set_countable.mpr (p.support.image _)⟩) :
    Y × {s : Set ((X × Bool) × Twig) // #s ≤ ℵ₀})
  have agree (p q : Prep X Y) (h : f p = f q) (i) (m : i ∈ p.active) :
      p.tree i = q.tree i := by
    have hm : (i,p.tree i) ∈ (f q).2.val := by
      rw [← h]
      exact ⟨i,m,rfl⟩
    obtain ⟨j,_,e⟩ := hm
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    exact eq.symm
  have inj : Function.Injective f := by
    intro p q h
    have a : p.aux = q.aux := congrArg Prod.fst h
    have t : p.tree = q.tree := by
      funext i
      by_cases m : i ∈ p.active
      · exact agree _ _ h _ m
      by_cases l : i ∈ q.active
      · exact (agree _ _ h.symm _ l).symm
      exact (Prep.off m).trans (Prep.off l).symm
    cases p
    cases q
    congr
  have inf := aleph0_lt_continuum.le.trans sc
  exact (mk_le_of_injective inj).trans (prod inf sy (countSets inf pow
    (prod inf (prod inf sx (boolWidth inf)) (twigWidth.trans sc))))

abbrev Site (θ κ : Cardinal.{0}) := Index θ × Index κ × ℕ
def clock (x : Site θ κ) := x.1.toOrd.val
abbrev Label (θ κ : Cardinal.{0}) (Y : Type) :=
  Index κ ⊕ (Prep (Site θ κ) Y ⊕ Board (Site θ κ))

theorem width (sc : 𝔠 ≤ κ) (le : θ ≤ κ) (pow : κ ^ ℵ₀ ≤ κ)
    (sy : #Y ≤ κ) : #(Label θ κ Y) ≤ κ := by
  have inf := aleph0_lt_continuum.le.trans sc
  have b : #(Index κ) ≤ κ := (mk_ord_toType _).le
  have s : #(Site θ κ) ≤ κ :=
    prod inf ((mk_ord_toType _).le.trans le) (prod inf b (mk_nat.le.trans inf))
  exact smallSum inf b (smallSum inf (prepWidth sc pow s sy) (boardWidth sc s))

end
end PaperII.HighSecond
