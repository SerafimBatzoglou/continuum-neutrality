import PaperII.HighSecondRoster

/-! # The main tree of simultaneous side profiles

At height δ a profile stores, for every n and both sides, the entire
orbit below a node of length δ. Restricting all representatives to an
earlier height gives the unique predecessor. Two profiles bounded by
the same preparation are comparable.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

def twigTree : Tree Twig where
  ht := Twig.len
  rel := Twig.Same
  refl := Twig.Same.refl
  trans := Twig.Same.trans
  mono h := h.1
  pred x i h := ⟨x.take i,Twig.take_same h,rfl⟩
  unique := Twig.Same.unique

structure Profile where
  ht : Level
  store : ℕ × Bool → Set Twig
  exact : ∀ k, ∃ x, x.len = ht ∧ store k = {y | y.Near x}

namespace Profile

def collect (i : Level) (f : ℕ × Bool → Twig) : Profile :=
  ⟨i,fun k => {y | y.Near ((f k).take i)},fun _ => ⟨_,rfl,rfl⟩⟩

theorem onto : Function.Surjective
    (fun z : Level × (ℕ × Bool → Twig) => collect z.1 z.2) := by
  intro p
  choose f h e using p.exact
  refine ⟨(p.ht,f),?_⟩
  have eq : (collect p.ht f).store = p.store := by
    funext k
    change {y | y.Near ((f k).take p.ht)} = p.store k
    rw [e k,← h k,Twig.take,Twig.make_self]
  change collect p.ht f = p
  cases p
  unfold collect at eq ⊢
  simp only at eq
  congr

theorem size : #Profile ≤ 𝔠 := by
  have inf : ℵ₀ ≤ (𝔠 : Cardinal.{0}) := aleph0_lt_continuum.le
  refine (mk_le_of_surjective onto).trans (Continuum.Iteration.ListName.prod inf
    (level_card.le.trans aleph_one_le_continuum) ?_)
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right twigWidth).trans
    ((power_le_power_left (aleph0_pos.trans aleph0_lt_continuum).ne'
      (mk_le_aleph0_iff.mpr inferInstance)).trans_eq continuum_power_aleph0)

def Below (p q : Profile) := p.ht ≤ q.ht ∧ ∀ k, p.store k ⊆ q.store k

variable {p q r : Profile}
theorem Below.refl (p : Profile) : p.Below p := ⟨le_rfl,fun _ => Subset.rfl⟩
theorem Below.trans (h : p.Below q) (l : q.Below r) : p.Below r :=
  ⟨h.1.trans l.1,fun k => (h.2 k).trans (l.2 k)⟩

theorem bound {k x} (m : x ∈ p.store k) : x.len ≤ p.ht := by
  obtain ⟨t,h,e⟩ := p.exact k
  rw [e] at m
  exact (show x.Near t from m).1.trans_eq h

theorem prior {k x y} (m : x ∈ p.store k) (n : y ∈ p.store k) (h : x.len ≤ y.len) :
    x.Near y := by
  obtain ⟨t,_,e⟩ := p.exact k
  rw [e] at m n
  exact Twig.Near.of_top m n h

theorem Below.compare (h : p.Below r) (l : q.Below r) (e : p.ht ≤ q.ht) : p.Below q := by
  refine ⟨e,?_⟩
  intro k x mx
  obtain ⟨y,a,u⟩ := q.exact k
  have n : y ∈ q.store k := by rw [u]; exact Twig.Near.refl _
  rw [u]
  exact prior (h.2 k mx) (l.2 k n) ((bound mx).trans (e.trans_eq a.symm))

theorem Below.unique (h : p.Below r) (l : q.Below r) (e : p.ht = q.ht) : p = q := by
  have s := funext fun k => (h.compare l e.le).2 k |>.antisymm ((l.compare h e.ge).2 k)
  cases p
  cases q
  congr

theorem predecessor (p : Profile) (i : Level) (l : i ≤ p.ht) :
    ∃ q : Profile, q.Below p ∧ q.ht = i := by
  choose f h e using p.exact
  refine ⟨collect i f,⟨l,?_⟩,rfl⟩
  intro k x m
  rw [e k]
  exact Twig.Near.trans m (Twig.take_same (l.trans_eq (h k).symm)).near

def tree : Tree Profile :=
  ⟨ht,Below,Below.refl,Below.trans,fun h => h.1,predecessor,Below.unique⟩

end Profile

abbrev History := Profile ⊕ Twig
abbrev Registry := Roster History

theorem history_large : ℵ₀ < #History := by
  let f (i : Level) : History := Sum.inr (Twig.make i (fun _ => 0))
  have inj : Function.Injective f := fun _ _ h => congrArg Twig.len (Sum.inr.inj h)
  exact aleph0_lt_aleph_one.trans_le (level_card.ge.trans (mk_le_of_injective inj))

theorem registry_size : #Registry ≤ 𝔠 :=
  Roster.size (smallSum aleph0_lt_continuum.le Profile.size twigWidth)

abbrev Slot (θ κ : Cardinal.{0}) := Index θ × Index κ
def site (a : Slot θ κ) (n : ℕ) : Site θ κ := (a.1,a.2,n)
def pin (a : Slot θ κ) (k : ℕ × Bool) := (site a k.1,k.2)
def Tracks (s : State (Site θ κ)) (a : Slot θ κ) (p : Profile) :=
  ∀ k, ∀ x ∈ p.store k, x.Near (s (pin a k))

theorem Tracks.down {s t : State (Site θ κ)} {a : Slot θ κ} {p : Profile}
    (h : Tracks s a p) (l : Extend s t) : Tracks t a p :=
  fun k _ m => (h _ _ m).trans (l (pin a k))

theorem Tracks.compare {s : State (Site θ κ)} {a : Slot θ κ} {p q : Profile}
    (h : Tracks s a p) (l : Tracks s a q) (e : p.ht ≤ q.ht) : p.Below q := by
  refine ⟨e,?_⟩
  intro k x mx
  obtain ⟨y,b,u⟩ := q.exact k
  have n : y ∈ q.store k := by rw [u]; exact Twig.Near.refl _
  rw [u]
  exact Twig.Near.of_top (h k _ mx) (l k _ n) ((Profile.bound mx).trans (e.trans_eq b.symm))

theorem Tracks.stored {s : State (Site θ κ)} {a : Slot θ κ} {p : Profile} (h : Tracks s a p)
    {k x} (m : x.Near (s (pin a k))) (l : x.len ≤ p.ht) : x ∈ p.store k := by
  obtain ⟨y,b,u⟩ := p.exact k
  have n : y ∈ p.store k := by rw [u]; exact Twig.Near.refl _
  rw [u]
  exact Twig.Near.of_top m (h k _ n) (l.trans_eq b.symm)

theorem fill_slot (p : Prep (Site θ κ) Registry) (a : Slot θ κ) (i : Level) :
    ∃ q ≤ p, ∃ t, Tracks q.tree a t ∧ t.ht = i := by
  let u := fun k => if k ∈ range (pin a) then
    (p.tree k).take (max i (p.tree k).len) else p.tree k
  have cnt : {k | first < (u k).len}.Countable := by
    refine (p.support.union (countable_range (pin a))).mono ?_
    intro k h
    by_cases e : k ∈ range (pin a)
    · exact Or.inr e
    exact Or.inl (by simpa only [mem_ofPred_eq,u,ite_eq_right e] using h)
  let q : Prep (Site θ κ) Registry := ⟨p.aux,u,cnt⟩
  have le : q ≤ p := by
    refine ⟨le_rfl,?_⟩
    intro k
    change (p.tree k).Near (u k)
    unfold u
    split
    · exact (Twig.take_ext (le_max_right _ _)).near
    exact Twig.Near.refl _
  refine ⟨q,le,Profile.collect i (u ∘ pin a),?_,rfl⟩
  intro k x m
  have l : i ≤ (u (pin a k)).len := by
    rw [show u (pin a k) = _ from ite_eq_left (mem_range_self k)]
    exact le_max_left _ _
  exact Twig.Near.trans m (Twig.take_same l).near

end
end PaperII.HighSecond
