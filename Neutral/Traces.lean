import Moore.HullClosure
import Moore.SmallPFA

/-! Countable traces of arbitrary dense decisions. The first bridge uses
Moore's typed Proper, the second uses the iteration master theorem directly.
No chain condition on P or bound on the sizes of antichains is needed. -/
namespace Neutral.Local
open Moore Moore.Iteration Set Cardinal
open Continuum (Compatible Index Value)
open scoped Classical
noncomputable section

def Traces (P : Type) [Preorder P] : Prop :=
  ∀ (J : Type), Countable J → ∀ D : J → Set P, (∀ j p, ∃ d ≤ p, d ∈ D j) →
  ∀ p : P, ∃ q ≤ p, ∃ s : Set P, s.Countable ∧
    ∀ j r, r ≤ q → ∃ d ∈ s, d ∈ D j ∧ Continuum.Compatible r d

theorem of_proper {P : Type} [Preorder P] (h : Moore.PhiTree.Proper P) : Traces P := by
  obtain ⟨X,c,d,f,inj,small,master⟩ := h
  intro J cnt D dense p
  let g : Skolem.Rule X := fun l => ⟨f l.toFinset,small _⟩
  let A := insert (c p) (range (d ∘ D))
  let M := Skolem.hull g A
  have sub : A ⊆ M := Skolem.contains _ _
  have cm : M.Countable := Skolem.countable _ ((countable_range _).insert _)
  have closed (a : Finset X) (ha : (↑a : Set X) ⊆ M) : f a ⊆ M := by
    have k := Skolem.closed_hull g A a.toList (fun x hx => ha (Finset.mem_toList.mp hx))
    simpa [g,M] using k
  obtain ⟨q,hq,b⟩ := master M cm closed p (sub (mem_insert _ _))
  refine ⟨q,hq,c ⁻¹' M,cm.preimage inj,?_⟩
  intro j r hr
  obtain ⟨x,hx,mx,k⟩ := b (D j) (sub (Or.inr ⟨j,rfl⟩)) (dense j) r hr
  exact ⟨x,mx,hx,k⟩

open Moore.Traces
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {α : O} {F : Language A L W B}

theorem of_rich (R : Presentation F α) (models : Rich F α) : Traces (Cond F R) := by
  intro J cnt D dense p
  obtain ⟨enc⟩ := (Cardinal.le_def _ _).mp (mk_ord_toType #(Cond F R)).ge
  let tag (x : Cond F R) := (enc x).toOrd.val
  have inj : Function.Injective (F.obj ∘ tag) :=
    F.ord_inj.comp (Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp enc.injective))
  let φ (j : J) (r : Plan A L) (a : O) :=
    ∃ d : Cond F R, d.plan = r ∧ d ∈ D j ∧ tag d = a
  obtain ⟨M,N,m,np,_,known,hit⟩ := models p.plan p.good ∅ countable_empty _ cnt φ
  have ds (j : J) : Moore.Iteration.Dense F α (fun r (_ : Unit) => ∃ a, φ j r a) := by
    intro r hr u
    obtain ⟨x,rfl⟩ := R.cover hr
    obtain ⟨d,hd,hj⟩ := dense j x
    exact ⟨d.plan,u,d.good,hd,le_rfl,tag d,d,rfl,hj,rfl⟩
  obtain ⟨v,hv,hvp,mv,_⟩ :=
    add_master F R.persistent N.model m.count m.shape p.good (N.unpack _ _ p.good np)
  obtain ⟨q,rfl⟩ := R.cover hv
  refine ⟨q,hvp,(F.obj ∘ tag) ⁻¹' M,m.count.preimage inj,?_⟩
  intro j r hr
  obtain ⟨t,_,nt,_,_,dt,⟨y,hy,hyr,hyt⟩,_⟩ :=
    m.master R.persistent _ r.good (contains_mono F hr mv) _ (known j) (ds j) ()
  obtain ⟨_,md,d,rfl,hj,rfl⟩ := hit j t nt dt
  obtain ⟨x,rfl⟩ := R.cover hy
  exact ⟨d,md,hj,x,hyr,hyt⟩

variable {P J : Type} [Preorder P] {τ : Cardinal.{0}}

/-- A fixed set of codes indexed only by countable subsets and coordinates. -/
abbrev Codes (P J : Type) := J → {s : Set P // #s ≤ ℵ₀}
def interpret (t : Codes P J) (j : J) : Value P := readSet (t j).val

omit [Preorder P] in
theorem small [Countable J] (inf : ℵ₀ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #P ≤ τ) :
    #(Codes P J) ≤ τ := by
  have b := (mk_bounded_set_le P ℵ₀).trans
    ((power_le_power_right (max_le size inf)).trans pow)
  rw [Codes,mk_arrow,lift_id,lift_id]
  exact (power_le_power_right b).trans
    ((power_le_power_left (aleph0_pos.trans_le inf).ne'
      (mk_le_aleph0_iff.mpr inferInstance)).trans pow)

theorem local_name [Countable J] (h : Traces P) (X : J → Value P) (p : P) :
    ∃ q ≤ p, ∃ t : Codes P J, ∀ j, ∀ r ≤ q,
      (interpret t j).atCond r ↔ (X j).atCond r := by
  let D (j : J) := {d : P | (X j).atCond d ∨ ∀ s ≤ d, ¬ (X j).atCond s}
  have dense (j : J) (d : P) : ∃ s ≤ d, s ∈ D j := by
    by_cases a : ∃ s ≤ d, (X j).atCond s
    · obtain ⟨s,l,b⟩ := a; exact ⟨s,l,.inl b⟩
    exact ⟨d,le_rfl,.inr (fun s l b => a ⟨s,l,b⟩)⟩
  obtain ⟨q,l,S,cS,k⟩ := h J inferInstance D dense p
  let t : Codes P J := fun j => ⟨{s ∈ S | (X j).atCond s},
    le_aleph0_iff_set_countable.mpr (cS.mono (fun _ a => a.1))⟩
  refine ⟨q,l,t,?_⟩
  intro j r hr
  constructor
  · intro a
    apply (X j).regular
    intro s hs
    obtain ⟨v,hv,d,hd,vd⟩ := a s hs
    exact ⟨v,hv,(X j).down vd hd.2⟩
  · intro a s hs
    obtain ⟨d,hd,b,v,vs,vd⟩ := k j s (hs.trans hr)
    have pos := b.resolve_right (fun bad => bad v vd ((X j).down (vs.trans hs) a))
    exact ⟨v,vs,d,⟨hd,pos⟩,vd⟩

theorem enumerates (h : Traces P) (inf : ℵ₀ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #P ≤ τ) :
    Continuum.Preparation.Enumerates P ℵ₀ τ := by
  have : Countable (Index ℵ₀) := mk_le_aleph0_iff.mp (mk_ord_toType _).le
  exact Continuum.Preparation.Enumerates.of_small (small inf pow size)
    interpret (local_name h)

theorem enumerates_of_rich (R : Presentation F α) (models : Rich F α)
    (inf : ℵ₀ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) (size : #(Cond F R) ≤ τ) :
    Continuum.Preparation.Enumerates (Cond F R) ℵ₀ τ :=
  enumerates (of_rich R models) inf pow size

end
end Neutral.Local
