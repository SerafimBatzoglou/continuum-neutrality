import PaperII.HighSecondModels

/-! # Preservation of ω₁ and collapse of every nonzero ordinal below θ -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

open Skolem
open Continuum (Value)
open Continuum.Value (some_at)
open Continuum.Iteration.ListName (prod)
variable {T : Presentation P.F θ.ord}

theorem visit {x : Object} (hi : Order.succ i ≤ θ.ord)
    (hx : x ∈ P.F.H (Order.succ i)) (p : Cond _ T) :
    ∃ q ≤ p, ∃ z ∈ P.F.nodes q.plan.gens (Order.succ i), x ∈ z := by
  obtain ⟨_,g,C,extra,steps⟩ := P.topModel
  let seed : Set (Tag Object (Label θ κ Y) Unit) := {Tag.raw (P.F.obj i),Tag.raw x}
  obtain ⟨S,e⟩ := Skolem.prepare P.geom C extra θ.ord p.plan seed
    ((countable_singleton _).insert _) (fun (_ : Unit) _ _ (_ : Unit) => False) Tag.factor
  obtain ⟨v,hv,le,mv,_⟩ :=
    steps S e.std.count e.auxiliary e.std e.stage _ p.good e.known
  obtain ⟨q,rfl⟩ := T.cover hv
  have known : P.F.obj i ∈ objects S := e.params (Or.inl rfl)
  exact ⟨q,le,_,mv _ hi (P.F.active_succ known),e.params (Or.inr rfl),hx⟩

theorem regular (T : Presentation P.F θ.ord) : Continuum.StationaryName.RegularIn ℵ₁ (Cond _ T) := by
  intro δ hδ p f total single cof
  have cnt : Countable δ.ToType :=
    mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp ((mk_toType _).trans_lt (lt_ord.mp hδ)))
  let D (j : δ.ToType) := {r : Cond _ T | ∃ x, (f j x).atCond r}
  obtain ⟨q,l,all⟩ := P.topModel.cover T δ.ToType D p
    (fun j r h => (some_at ..).mp (total j) _ h)
  choose s sm sub pred using all
  choose val ok using fun j (d : s j) => show ∃ x, (f j x).atCond d from sub j d.property
  have : ∀ j, Countable (s j) := fun j => (sm j).to_subtype
  let u (i : Σ j, s j) := P.F.obj (val i.1 i.2).toOrd.val
  obtain ⟨b,hb⟩ := bound_in_model P.F (countable_range u)
  obtain ⟨r,hr,j,hj⟩ := (some_at ..).mp (cof b) q l
  obtain ⟨t,m,x,a⟩ := (some_at ..).mp hj r le_rfl
  obtain ⟨d,md,v,vt,vd⟩ := pred j _ (m.trans hr)
  let i : Σ j, s j := ⟨j,d,md⟩
  have e := single v (vt.trans (m.trans (hr.trans l))) j _ _
    ((f _ _).down vt a) ((f _ _).down vd (ok j ⟨d,md⟩))
  exact (hb _ ⟨i,rfl⟩).not_ge (x.property.trans_eq e)

/-- The graph enumeration argument of Moore.Iteration.collapse_at, using
the guarded master instead of an unrestricted elementary model. -/
theorem collapse (T : Presentation P.F θ.ord) (β : O) (pos : 0 < β)
    (hb : Order.succ β < θ.ord) : Surjects (Cond _ T) (Index ℵ₁) β.ToType := by
  choose list hl using list_node P.F β pos
  let j := Order.succ β
  let graph (i : Index ℵ₁ × ℕ) (y : β.ToType) (p : Cond P.F T) :=
    ∃ x ∈ P.F.nodes p.plan.gens j, P.F.height x = i.1.toOrd.val ∧ list x i.2 = y
  have down (i y p q) (le : q ≤ p) (h : graph i y p) : graph i y q := by
    obtain ⟨x,hx,h⟩ := h
    exact ⟨x,(le _ hb.le).1 hx,h⟩
  have single (i y z p) (hy : graph i y p) (hz : graph i z p) : y = z := by
    obtain ⟨x,hx,ex,rfl⟩ := hy
    obtain ⟨t,ht,et,rfl⟩ := hz
    have e := ex.trans et.symm
    rcases p.good.chain _ hb.le hx ht with he|lt|lt
    · rw [he]
    · exact False.elim (lt.1.ne e)
    · exact False.elim (lt.1.ne e.symm)
  have hits (p : Cond P.F T) (y) : ∃ q ≤ p, ∃ i, graph i y q := by
    obtain ⟨q,hq,x,hx,mem⟩ := visit hb.le
      (P.F.ord_lt (lt_trans y.toOrd.property (Order.lt_succ β))) p
    have props : x.Countable ∧ P.F.height x < (ℵ₁ : Cardinal.{0}).ord := by
      obtain ⟨g,hg,ha,rfl⟩ := hx
      obtain ⟨cnt,_,_,_,shape⟩ := q.good.gen _ hg
      exact ⟨cnt.mono inter_subset_left,P.geom.heights θ.ord _ hb _ (shape _ ha)⟩
    obtain ⟨n,hn⟩ := hl x props.1 y mem
    let δ : Index ℵ₁ := Ordinal.ToType.mk ⟨_,props.2⟩
    exact ⟨q,hq,(δ,n),x,hx,by simp [δ,Ordinal.ToType.toOrd],hn⟩
  let _ := Continuum.Index.nonempty aleph0_lt_aleph_one.le
  apply (from_partial (Ordinal.ToType.mk ⟨0,pos⟩) graph down single hits).reindex
  rw [mk_ord_toType]
  exact prod aleph0_lt_aleph_one.le (mk_ord_toType _).le (mk_nat.le.trans aleph0_lt_aleph_one.le)

theorem arithmetic (T : Presentation P.F θ.ord) (sz : #(Cond _ T) ≤ κ)
    (lo : SeparateReals (Cond _ T) κ) : Outcome (Cond _ T) θ κ := by
  have cc := T.chain P.chain.2
  have first' := regular T
  have above {ρ} (h : θ ≤ ρ) := preserved_above P.h.regular P.high cc h
  have high := reg_of_cc P.h.regular P.high le_rfl cc
  have firstCard := preserved_of_regular first'
  have second : SecondUncountable (Cond _ T) θ :=
    ⟨P.h.large,firstCard,first',above le_rfl,high,
      fun β pos hb => collapse T β pos ((isSuccLimit_ord P.high.le).succ_lt hb)⟩
  exact ⟨sz,cc,second,fun _ le => above le,Neutral.Local.enumerates
    (P.traces P.topModel T) (P.high.trans P.lt).le P.pow sz,lo⟩

end Program
end
end PaperII.HighSecond
