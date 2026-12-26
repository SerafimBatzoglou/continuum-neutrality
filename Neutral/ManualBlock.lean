import Neutral.Manual
import Moore.BlockWorld
import Moore.BlockRawCC

/-! Adapt the block lemmas of Moore.BlockSignals, Moore.BlockWorld and
Moore.BlockRawCC to an arbitrary manual. The raw thinning lemma, order,
interpretation of labels and projection are unchanged. -/
namespace Moore.Mixed.Block
open Set Branches Traces
open Continuum (Index Cohen)
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q : Type} {A : Type u}
  {τ : Cardinal.{0}}

namespace Table
variable (C : Table T Idx S)
variable (H : Iteration.Skeleton A (Alphabet J Idx V) (C.OrderSpace V)) (k : O)
  [Preorder Q] (toPlan : Q → Iteration.Plan A (Alphabet J Idx V))
  (b : Iteration.Manual Q Idx)

def stageVote (p : Iteration.Plan A (Alphabet J Idx V)) (u : Idx × ℕ) (d : Bool) : Prop :=
  ∃ q, H.before k p (toPlan q) ∧
    (if d then (b.book u.1 u.2).atCond q else (b.book u.1 u.2).no.atCond q)

def stageAccepts (d : Option (Alphabet J Idx V)) (p : Iteration.Plan A (Alphabet J Idx V)) :=
  pack (unpack d) = d ∧
    Check (C.paths (C.stage k)) (C.stageVote H k toPlan b p) (unpack d)

theorem stageNil (p : Iteration.Plan A (Alphabet J Idx V)) :
    C.stageAccepts H k toPlan b none p := by
  refine ⟨ite_eq_left rfl,?_⟩
  constructor <;> simp [unpack,blank]

theorem stageVote_down {p q} (h : H.before k p q) {u d}
    (a : C.stageVote H k toPlan b q u d) : C.stageVote H k toPlan b p u d := by
  obtain ⟨z,le,m⟩ := a
  exact ⟨z,H.trans h le,m⟩

theorem stageAccepts_down {p q} (h : H.before k p q) {d}
    (a : C.stageAccepts H k toPlan b d q) : C.stageAccepts H k toPlan b d p :=
  ⟨a.1,fun x m => ⟨(a.2.branch x m).1,C.stageVote_down H k toPlan b h (a.2.branch x m).2⟩,
    a.2.unique,fun x m => ⟨(a.2.color x m).1,C.stageVote_down H k toPlan b h (a.2.color x m).2⟩,
    a.2.safe⟩

end Table
end
end Moore.Mixed.Block

namespace Moore.Mixed.Block.Table
open Set Branches Traces
open Iteration (Skeleton Signals Cond Manual Presentation)
open Continuum (Index Cohen)
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q : Type} {A : Type u} {τ : Cardinal.{0}}
  (C : Table T Idx S)
  (H : Skeleton A (Alphabet J Idx V) (C.OrderSpace V))
  {D E : O → Signals A (Alphabet J Idx V)} {i : O}

theorem stageAccepts_adjust (h : ∀ j ≤ i, D j = E j)
    (R : Presentation (H.language D) i) (b : Manual (Cond _ R) Idx) :
    C.stageAccepts H (Order.succ i) (fun q : Cond _ R => q.plan) b =
      C.stageAccepts H (Order.succ i) (fun q : Cond _ (H.adjust h R) => q.plan) (H.shift h R b) := by
  funext d p
  have same : C.stageVote H (Order.succ i) (fun q : Cond _ R => q.plan) b p =
      C.stageVote H (Order.succ i) (fun q : Cond _ (H.adjust h R) => q.plan) (H.shift h R b) p := by
    funext x e
    apply propext
    cases e
    · constructor
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
    · exact ⟨fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩,fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩⟩
  unfold stageAccepts
  rw [same]

variable (D : O → Signals A (Alphabet J Idx V))
  [Preorder Q] {toPlan : Q → Iteration.Plan A (Alphabet J Idx V)} {b : Manual Q Idx}

theorem refineManual (aligned : C.Aligned H)
    (eq : (D i).accepts = C.stageAccepts H i toPlan b)
    (d : Option (Alphabet J Idx V)) (r : Cohen V Bool) (hr : r ≤ (unpack d).bits) :
    ∃ e : Option (Alphabet J Idx V), (unpack e).bits = r ∧
      ∀ w, (H.language D).allowed i w d →
        (H.language D).allowed i w e ∧ H.value i e ≤ H.value i d := by
  let a := {(unpack d) with bits := r}
  refine ⟨pack a,by rw [unpack_pack],?_⟩
  intro w hw
  refine ⟨?_,?_⟩
  · by_cases e : w = ∅
    · exact Or.inl (Or.inr e)
    have hit : H.Positive i w ((D i).accepts d) := by
      rcases hw with (rfl|he)|m
      · obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr e
        exact ⟨p,⟨p,hp,H.refl _ _⟩,(D i).nil _⟩
      · contradiction
      · exact m
    obtain ⟨p,hp,m⟩ := hit
    rw [eq] at m
    refine Or.inr ⟨p,hp,?_⟩
    rw [eq]
    unfold stageAccepts
    rw [unpack_pack]
    exact ⟨rfl,m.2.branch,m.2.unique,m.2.color,m.2.safe⟩
  · rw [aligned,aligned,unpack_pack]
    exact ⟨le_rfl,le_rfl,hr⟩

def manualCohen
    (K : Skeleton A (Alphabet J Idx (Index τ × ℕ)) (C.OrderSpace (Index τ × ℕ)))
    (U : O → Signals A (Alphabet J Idx (Index τ × ℕ)))
    {read : Q → Iteration.Plan A (Alphabet J Idx (Index τ × ℕ))} {book : Manual Q Idx}
    (aligned : C.Aligned K)
    (eq : (U (Order.succ 0)).accepts = C.stageAccepts K (Order.succ 0) read book) :
    Iteration.FirstCohen (K.language U) τ where
  bits d := (unpack d).bits
  mono w d e _ _ h := by
    change K.value (Order.succ 0) d ≤ K.value (Order.succ 0) e at h
    rw [aligned,aligned] at h
    exact h.2.2
  refine := C.refineManual K U aligned eq

section Decisions
variable {R : Presentation (H.language D) i} {g : Set (Cond _ R)}

theorem stageVote_plan (book : Manual (Cond _ R) Idx) (p : Cond _ R) (u : Idx × ℕ) (d : Bool) :
    C.stageVote H (Order.succ i) (fun q : Cond _ R => q.plan) book p.plan u d ↔
      if d then (book.book u.1 u.2).atCond p else (book.book u.1 u.2).no.atCond p := by
  constructor
  · rintro ⟨q,le,z⟩
    have h : p ≤ q := (H.through D i _ _).mpr le
    cases d
    · exact (book.book _ _).no.down h z
    · exact (book.book _ _).down h z
  · exact fun h => ⟨p,H.refl _ _,h⟩

end Decisions
end
end Moore.Mixed.Block.Table

namespace Moore.Mixed.Block
open Set Cardinal Branches Traces
open Continuum (Cohen)
open Continuum.Delta
open scoped Classical
noncomputable section
universe u

variable {T : Template} {Idx V S J Q I X : Type} {A : Type u}
  {κ ρ : Cardinal.{0}}

namespace Table
variable (C : Table T Idx S)
  (H : Iteration.Skeleton A (Alphabet J Idx V) (C.OrderSpace V))
  (D : O → Iteration.Signals A (Alphabet J Idx V))
  [Preorder Q] {toPlan : Q → Iteration.Plan A (Alphabet J Idx V)}
  {b : Iteration.Manual Q Idx} {i : O}

theorem manualCC (aligned : C.Aligned H)
    (eq : (D (Order.succ i)).accepts = C.stageAccepts H (Order.succ i) toPlan b)
    (reg : κ.IsRegular) (high : ℵ₁ < κ) (le : ρ ≤ κ)
    (cc : Iteration.CC (H.language D) i ρ) :
    Iteration.BlockCC (H.language D) i κ := by
  intro I big p hp f hf
  let k := Order.succ i
  have acc (a : I) : C.stageAccepts H k toPlan b (f a) (p a) := by
    rcases hf a _ (H.sat_self k (p a)) with (e|e)|⟨z,⟨x,m,h⟩,hz⟩
    · rw [e]
      exact C.stageNil H k toPlan b _
    · exact ((singleton_nonempty _).ne_empty e).elim
    · rw [eq] at hz
      obtain rfl := mem_singleton_iff.mp m
      exact C.stageAccepts_down H k toPlan b h hz
  let g := fun a => unpack (f a)
  obtain ⟨t,ht,thin⟩ := Raw.thin reg high big g
  obtain ⟨a,c,ne,r,hr,ra,rc⟩ := cc t (le.trans ht) (fun a => p a) (fun a => hp a)
  have diff : a.val ≠ c.val := fun e => ne (Subtype.ext e)
  have aa := thin a a.property c c.property diff
  obtain ⟨u,ua,uc⟩ := aa.bits
  let y := (g a).join (g c) u
  have ya : value (C.paths (C.stage k)) y ≤ value (C.paths (C.stage k)) (g a) :=
    Raw.extends_value _ Finset.subset_union_left Finset.subset_union_left ua
  have yc : value (C.paths (C.stage k)) y ≤ value (C.paths (C.stage k)) (g c) :=
    Raw.extends_value _ Finset.subset_union_right Finset.subset_union_right uc
  have good : C.stageAccepts H k toPlan b (pack y) r := by
    have l := C.stageAccepts_down H k toPlan b ((H.through D i _ _).mp ra) (acc a)
    have m := C.stageAccepts_down H k toPlan b ((H.through D i _ _).mp rc) (acc c)
    unfold stageAccepts
    rw [unpack_pack]
    exact ⟨rfl,aa.check l.2 m.2 u⟩
  refine ⟨a,c,diff,r,hr,ra,rc,pack y,?_⟩
  intro w hw
  refine ⟨Or.inr ⟨r,hw,by rw [eq]; exact good⟩,?_⟩
  change H.value k (pack y) ≤ H.value k (f a) ∧ H.value k (pack y) ≤ H.value k (f c)
  rw [aligned,aligned,aligned,unpack_pack]
  exact ⟨ya,yc⟩

end Table
end
end Moore.Mixed.Block
