import Neutral.LongSize
/-! Adapt the argument of Continuum.LocalCompression to strict
hereditary branching below θ. An ω₂ chain condition in the original
ground would be too strong for this iteration. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

def Narrow : SmallName θ P → Prop
  | .node I _ _ x => #I < θ ∧ ∀ i, Narrow (x i)

theorem Narrow.map {u : SmallName θ P} (m : Narrow u) (f : P → R) :
    Narrow (SmallName.map f u) := by
  induction u with
  | node I h a x ih =>
    rw [Narrow] at m
    rw [SmallName.map,Narrow]
    exact ⟨m.1,fun i => ih i (m.2 i)⟩

variable [Preorder P]
theorem select (reg : θ.IsRegular) (cc : ChainCondition θ P)
    {I : Type} (size : #I < θ) (s : I → Set P) (p : P) :
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ #(Σ i, ↥(t i)) < θ ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u := by
  choose t sub anti pred using fun i => antichain (s i)
  refine ⟨p,le_rfl,t,sub,?_,fun i r _ => pred i r⟩
  rw [mk_sigma]
  apply sum_lt_of_isRegular reg size
  intro i
  by_contra! h
  obtain ⟨a,b,n,g⟩ := cc.many (fun x : t i => x.val) h
  exact anti i a.property b.property (fun e => n (Subtype.ext e)) g

open Value bSet
variable [Nonempty P] {p : P}
theorem compress (reg : θ.IsRegular) (big : ℵ₁ < θ) (cc : ChainCondition θ P)
    (x : Obj P) {z f : Obj P} (tr : TransitiveAt z p)
    (bound : CoveredAt ℵ₁ z f p) (q : P) (qp : q ≤ p) (mem : (x ∈ᴮ z).atCond q) :
    ∃ r ≤ q, ∃ y : SmallName θ P, Narrow y ∧ (x =ᴮ y.interpretation).atCond r := by
  induction x generalizing q with
  | mk I a b ih =>
    let x : Obj P := .mk I a b
    have entry (i : I) (r) (rq : r ≤ q) (h : (b i).atCond r) : (a i ∈ᴮ z).atCond r :=
      tr x _ r (rq.trans qp) ((x ∈ᴮ z).down rq mem) (entry_mem x i h)
    let S (l : Index ℵ₁) := {r : P | r ≤ q ∧ ∃ i, (b i).atCond r ∧
      (bSet.pair (a i) (slot P l) ∈ᴮ f).atCond r ∧
      ∃ y : SmallName θ P, Narrow y ∧ (a i =ᴮ y.interpretation).atCond r}
    obtain ⟨r,rq,t,sub,size,hit⟩ := select reg cc ((mk_ord_toType _).le.trans_lt big) S q
    let B := Σ l, ↥(t l)
    let d := fun j : B => j.2.val
    have ok (j : B) : d j ∈ S j.1 := sub _ j.2.property
    choose i on lab y ny ey using fun j : B => (ok j).2
    refine ⟨r,rq,.node B size.le d y,⟨size,ny⟩,?_⟩
    rw [interpretation,bSet.bv_eq,inf_at,all_at,all_at]
    constructor
    · intro k
      apply (imp_at ..).mpr
      intro u ur bk
      apply (exists_at d (fun j => (a k =ᴮ (y j).interpretation)) u).mpr
      intro s su
      have uq := ur.trans rq
      obtain ⟨v,vs,l,g⟩ := bound.1 _ u (uq.trans qp) (entry k _ uq bk) s su
      have vq := vs.trans (su.trans uq)
      obtain ⟨o,ov,w,lw,e⟩ := ih k v (vq.trans qp) (entry k _ vq ((b k).down (vs.trans su) bk))
      have ou := ov.trans (vs.trans su)
      obtain ⟨t,ht,c,co,ct⟩ := hit l o (ou.trans ur)
        ⟨ov.trans vq,k,(b k).down ou bk,Value.down _ ov g,w,lw,e⟩
      let j : B := ⟨l,t,ht⟩
      have cq := co.trans (ou.trans uq)
      have h := bound.2 (a k) (a (i j)) l c (cq.trans qp)
        (entry k _ cq ((b k).down (co.trans ou) bk))
        (entry _ _ cq ((b (i j)).down ct (on j)))
        (Value.down _ (co.trans ov) g) (Value.down _ ct (lab j))
      exact ⟨c,co.trans (ov.trans vs),j,ct,eq_trans h (Value.down _ ct (ey j))⟩
    · intro j
      apply (joint_at ..).mpr
      intro t _ td
      rw [some_at]
      exact fun s st => ⟨s,le_rfl,i j,(b (i j)).down (st.trans td) (on j),
        Value.down _ (st.trans td) (ey j)⟩


end
end Neutral.Long
