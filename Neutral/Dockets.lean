import Neutral.Signals
/-! The part of the old coloring order visible in the final model.
The numbering is explicit throughout. -/
namespace Neutral.Jobs
open Random Moore Moore.PhiTree Moore.Branches Set
open Continuum (Value)
open scoped Classical ENNReal
noncomputable section
variable {J : Type}

open Moore.Fiber

abbrev Marks := Finset (Entry Node)
abbrev Price := Node → Node → ℝ
abbrev Numbering := Node ↪ Level

def toll (w : Price) (a : Numbering) (y x : Entry Node) :=
  if x.2 = y.2 ∧ a x.1 < a y.1 then w x.1 y.1 else 0

structure Admitted (w : Price) (a : Numbering) (p : Marks) : Prop where
  unique : ∀ u ∈ p, ∀ v ∈ p, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2
  ok : ∀ v ∈ p, ∑ u ∈ p, toll w a v u < budget v.2.1

structure Docket (w : Price) (a : Numbering) (H : Set Marks) : Prop where
  each : ∀ p ∈ H, Admitted w a p
  dir : DirectedOn (· ≤ ·) H
  hit : ∀ x n, ∃ p ∈ H, ∃ k, (x,n,k) ∈ p

variable {T : Input (Space J)} {L : Listing (Space J)} {a : Numbering}
open Moore.FS
variable {R : NamedTree (Space J) Node}

theorem issued {G : Set (Trial R a)} (h : Trial.Meets G) :
    Docket (cost R) a (Trial.s '' G) := by
  constructor
  · rintro _ ⟨p,_,rfl⟩
    exact ⟨p.unique,p.ok⟩
  · rintro _ ⟨p,u,rfl⟩ _ ⟨q,v,rfl⟩
    obtain ⟨t,k,x,y⟩ := h.dir p u q v
    exact ⟨t.s,mem_image_of_mem _ k,x,y⟩
  intro x n
  obtain ⟨p,u,v⟩ := h.hits x n
  exact ⟨_,mem_image_of_mem _ u,v⟩

theorem accepted {H : Set Marks} (d : Docket (cost R) a H) :
    ∃ G : Set (Trial R a), Trial.Meets G := by
  let f (p : H) : Trial R a := ⟨p.val,(d.each p p.property).unique,(d.each p p.property).ok⟩
  refine ⟨range f,?_,?_⟩
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    obtain ⟨t,k,x,y⟩ := d.dir p p.property q q.property
    exact ⟨_,mem_range_self (f := f) (⟨t,k⟩ : H),x,y⟩
  intro x n
  obtain ⟨p,u,v⟩ := d.hit x n
  exact ⟨_,mem_range_self (f := f) (⟨p,u⟩ : H),v⟩

def Log (T : Input (Space J)) :=
  ¬ Legal T ∨ ∃ z, Sound T (row z) ∧ ∃ a H, Docket (fees T (row z)) a H

theorem store_log (h : TreeLaw T) (e : Entries T L)
    {G : Set (Trial (residual h L) a)} (g : Trial.Meets G) : Log T := by
  obtain ⟨z,w,t⟩ := save e
  exact .inr ⟨z,t,a,_,by rw [w,fees_eq h e]; exact issued g⟩

theorem read_log (m : Log T) : Trials T := by
  intro h
  obtain l|⟨z,w,n,H,d⟩ := m
  · exact (l ((legal T).mpr h)).elim
  have e := ((sound _ _).mp w).valid
  refine ⟨_,e,n,accepted (H := H) ?_⟩
  rwa [← fees_eq h e,recover]

end
end Neutral.Jobs
