import PaperII.HighSecondReader

/-! # Realizing the reader and both kinds of numbered trees -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Moore.PsiBool (lv lev lv_lt lv_lev)
open Moore.Reading
open Ordinal

namespace Program
open Continuum (Value)
open Continuum.Value (some_at imp_at)
open Moore.PsiBool (lv_inj lv_ord lev_lv exO_at Binary)
variable {P : Program θ κ Registry} {T : Presentation P.F θ.ord} {p q : Cond _ T}

abbrev state (p : Cond _ T) := (start p.plan).tree
abbrev roster (p : Cond _ T) := (start p.plan).aux

theorem roster_mono (l : q ≤ p) : roster q ≤ roster p := (read_mono l).1
theorem state_mono (l : q ≤ p) : Extend (state p) (state q) := (read_mono l).2

theorem change_roster {r : Registry} (l : r ≤ roster p) :
    ∃ q ≤ p, roster q = r := by
  let z := {start p.plan with aux := r}
  have le : z ≤ start p.plan := ⟨l,fun _ => Twig.Near.refl _⟩
  obtain ⟨q,k,h⟩ := install (p := p) le
  exact ⟨q,k,congrArg Prep.aux h⟩

theorem label (p : Cond _ T) (x : History) :
    ∃ q ≤ p, ∃ i, (i,x) ∈ (roster q).data := by
  obtain ⟨r,l,i,m⟩ := (roster p).number x
  obtain ⟨q,k,h⟩ := change_roster (p := p) l
  exact ⟨q,k,i,by rw [h]; exact m⟩

theorem profile (p : Cond _ T) (a : Slot θ κ) (i : Level) :
    ∃ q ≤ p, ∃ j t, (j,Sum.inl t) ∈ (roster q).data ∧ Tracks (state q) a t ∧ t.ht = i := by
  obtain ⟨z,l,t,m,e⟩ := fill_slot (start p.plan) a i
  obtain ⟨q,k,u⟩ := install (p := p) l
  have tr : Tracks (state q) a t := by rw [state,u]; exact m
  obtain ⟨r,b,j,h⟩ := label q (Sum.inl t)
  exact ⟨r,b.trans k,j,t,h,tr.down (state_mono b),e⟩

def key (T : Presentation P.F θ.ord) : PsiBool.Word (Cond _ T) :=
  fun i => Value.close fun p => lev i ∈ (roster p).key

theorem key_at {i} (m : i ∈ (roster p).key) : (key T (lv i)).atCond p := by
  intro q l
  refine ⟨q,le_rfl,?_⟩
  rw [lev_lv]
  exact Registry.mono (roster_mono l) m

def release (T : Presentation P.F θ.ord) (e : P.reader = Registry.reader) : Release T where
  key := key T
  decide p δ l m := by
    obtain ⟨y,h,k⟩ := (roster p).decide δ
    obtain ⟨q,b,u⟩ := change_roster (p := p) h
    refine ⟨q,b,y.word δ,y.clip δ,?_,inter_subset_right,Registry.target l m,?_⟩
    · rw [e]
      change Registry.reader.word (roster q) δ _
      rw [u]
      exact ⟨k,rfl⟩
    intro i hi r lr
    have le : roster r ≤ y := u ▸ roster_mono lr
    constructor
    · intro yes
      obtain ⟨s,a,d⟩ := yes r le_rfl
      rw [lev_lv] at d
      exact ⟨(k _ ((roster_mono a).trans le) i hi).mp d,hi⟩
    exact fun j => key_at ((k _ le i hi).mpr j.1)

def mainTree (T : Presentation P.F θ.ord) : Numbered (Cond _ T) Profile where
  tree := Profile.tree
  label p i x := (i,Sum.inl x) ∈ (roster p).data
  down l a := roster_mono l a
  single a b := Sum.inl.inj ((roster _).single a b)
  inj a b := (roster _).inj a b
  pred {p _ _ y} _ _ := label p (.inl y)

def sideTree (T : Presentation P.F θ.ord) (k : Site θ κ × Bool) : Numbered (Cond _ T) Twig where
  tree := twigTree
  label p i x := (i,Sum.inr x) ∈ (roster p).data ∧ x.Near (state p k)
  down l a := ⟨roster_mono l a.1,a.2.trans (state_mono l k)⟩
  single a b := Sum.inr.inj ((roster _).single a.1 b.1)
  inj a b := (roster _).inj a.1 b.1
  pred {p _ _ y} m rel := by
    obtain ⟨q,l,i,h⟩ := label p (Sum.inr y)
    exact ⟨q,l,i,h,(Twig.Same.near rel).trans (m.2.trans (state_mono l k))⟩

abbrev path (T : Presentation P.F θ.ord) (a : Slot θ κ) (i : O) : Value (Cond _ T) :=
  Value.close fun p => ∃ t, (mainTree T).label p (lev i) t ∧ Tracks (state p) a t

theorem tracked {a : Slot θ κ} {i : Level} {t : Profile} (m : (mainTree T).label p i t)
    (h : Tracks (state p) a t) : (path T a (lv i)).atCond p := by
  intro q l
  rw [lev_lv]
  exact ⟨q,le_rfl,t,(mainTree T).down l m,h.down (state_mono l)⟩

theorem tracking {a : Slot θ κ} {i : Level} (h : (path T a (lv i)).atCond p) :
    ∃ q ≤ p, ∃ t, (mainTree T).label q i t ∧ Tracks (state q) a t := by
  obtain ⟨q,l,t,m,e⟩ := h p le_rfl
  rw [lev_lv] at m
  exact ⟨q,l,t,m,e⟩

end Program
end
end PaperII.HighSecond
