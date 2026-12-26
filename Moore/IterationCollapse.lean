import Moore.IterationCardinals

/-!
# Identifying the second uncountable cardinal

At level β+1 the generic trace covers the β earlier ordinals. For each
height there is at most one node, even among compatible conditions. An
enumeration of each countable node therefore gives a partial Boolean
graph on ω₁ × ω covering β. Filling unused inputs and reindexing yields
the stated surjection from ω₁. No separate collapse premise is used.
-/

namespace Moore.Iteration
open Moore.Traces Set Cardinal
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ τ : Cardinal.{0}} {α β : O}

open Continuum.StationaryName (RegularIn)
open Continuum.Preparation (Preserved)
open Continuum.Value (some_at)
variable {F : Language A L W B} {P I Y : Type} [Preorder P] {κ : Cardinal.{0}}

def Surjects (P : Type) [Preorder P] (I Y : Type) : Prop :=
  ∃ f : I → Y → Value P, ∀ p : P, (∀ i, (⨆ y, f i y).atCond p) ∧
    (∀ i y z, (f i y).atCond p → (f i z).atCond p → y = z) ∧
    ∀ y, (⨆ i, f i y).atCond p

theorem from_partial (d : Y) (R : I → Y → P → Prop)
    (down : ∀ i y p q, q ≤ p → R i y p → R i y q)
    (unique : ∀ i y z p, R i y p → R i z p → y = z)
    (hits : ∀ p y, ∃ q ≤ p, ∃ i, R i y q) : Surjects P I Y := by
  let filled := fun i y p => R i y p ∨ (y = d ∧ ∀ q ≤ p, ¬ ∃ z, R i z q)
  have mono (i y p q) (le : q ≤ p) (h : filled i y p) : filled i y q := by
    rcases h with h|⟨e,h⟩
    · exact Or.inl (down _ _ _ _ le h)
    exact Or.inr ⟨e,fun r lr => h _ (lr.trans le)⟩
  have single (i y z p) (h : filled i y p) (k : filled i z p) : y = z := by
    rcases h with h|⟨hy,h⟩ <;> rcases k with k|⟨hz,k⟩
    · exact unique i _ _ _ h k
    · exact False.elim (k p le_rfl ⟨_,h⟩)
    · exact False.elim (h p le_rfl ⟨_,k⟩)
    · exact hy.trans hz.symm
  let f (i y) := Value.close (filled i y)
  have force (i y p) (h : filled i y p) : (f i y).atCond p :=
    fun q le => ⟨q,le_rfl,mono _ _ _ _ le h⟩
  refine ⟨f,fun p => ⟨?_,?_,?_⟩⟩
  · intro i
    apply (some_at ..).mpr
    intro q _
    by_cases h : ∃ r ≤ q, ∃ z, R i z r
    · obtain ⟨r,lr,y,hr⟩ := h
      exact ⟨r,lr,y,force _ _ _ (Or.inl hr)⟩
    · push Not at h
      exact ⟨q,le_rfl,d,force _ _ _ (Or.inr ⟨rfl,fun r lr ⟨z,hz⟩ => h r lr z hz⟩)⟩
  · intro i y z hy hz
    obtain ⟨q,lq,hq⟩ := hy p le_rfl
    obtain ⟨r,lr,hr⟩ := hz q lq
    exact single i y z r (mono i y _ _ lr hq) hr
  · intro y
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,hr,i,h⟩ := hits q y
    exact ⟨r,hr,i,force _ _ _ (Or.inl h)⟩

theorem Surjects.reindex {J : Type} [Nonempty I] (h : Surjects P I Y)
    (le : #I ≤ #J) : Surjects P J Y := by
  obtain ⟨e⟩ := (le_def _ _).mp le
  let g := Function.invFun e
  obtain ⟨f,hf⟩ := h
  refine ⟨fun j => f (g j),fun p => ⟨fun j => (hf p).1 _,fun j => (hf p).2.1 _,?_⟩⟩
  intro y
  apply (some_at ..).mpr
  intro q hq
  obtain ⟨r,hr,i,hi⟩ := (some_at ..).mp ((hf p).2.2 y) q hq
  exact ⟨r,hr,e i,by simpa only [g,Function.leftInverse_invFun e.injective i] using hi⟩

/-- Adding a trace through a countable elementary set simultaneously
makes a given member of H_{i+1} occur at this stage. -/
theorem cover_level (T : Presentation F α) (models : Rich F α)
    (i : O) (hi : Order.succ i ≤ α) {x : A} (hx : x ∈ F.H (Order.succ i))
    (p : Cond F T) : ∃ q ≤ p, ∃ z ∈ F.nodes q.plan.gens (Order.succ i), x ∈ z := by
  obtain ⟨M,N,m,np,sub,_⟩ := models p.plan p.good {F.obj i,x}
    ((countable_singleton x).insert _) Unit inferInstance (fun _ _ _ => True)
  obtain ⟨v,hv,hvp,mv,_⟩ :=
    add_master F T.persistent N.model m.count m.shape p.good (N.unpack _ _ p.good np)
  obtain ⟨q,rfl⟩ := T.cover hv
  exact ⟨q,hvp,_,mv _ hi (F.active_succ (sub (by simp))),sub (by simp),hx⟩

theorem cover_ord (T : Presentation F α) (models : Rich F α)
    (β : O) (hb : Order.succ β ≤ α) (y : β.ToType) (p : Cond F T) :
    ∃ q ≤ p, ∃ z ∈ F.nodes q.plan.gens (Order.succ β), F.obj y.toOrd.val ∈ z :=
  cover_level T models β hb (F.ord_lt (lt_trans y.toOrd.property (Order.lt_succ β))) p


theorem list_node (F : Language A L W B) (β : O) (pos : 0 < β) (x : Set A) :
    ∃ f : ℕ → β.ToType, x.Countable → ∀ y : β.ToType, F.obj y.toOrd.val ∈ x → ∃ n, f n = y := by
  let g := fun y : β.ToType => F.obj y.toOrd.val
  by_cases h : x.Countable ∧ (g ⁻¹' x).Nonempty
  · have inj : Function.Injective g :=
      F.ord_inj.comp (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective)
    obtain ⟨f,e⟩ := (h.1.preimage inj).exists_eq_range h.2
    exact ⟨f,fun _ _ h => e.le h⟩
  exact ⟨fun _ => Ordinal.ToType.mk ⟨0,pos⟩,fun hx y hy => False.elim (h ⟨hx,y,hy⟩)⟩

def CountableHeights (F : Language A L W B) (α : O) : Prop :=
  ∀ k < α, ∀ x, F.shape k x → F.height x < (ℵ₁ : Cardinal.{0}).ord

/-- Boolean graph of an ω₁-enumeration of each nonempty ordinal below
the final length. -/
theorem collapse_at (T : Presentation F α) (models : Rich F α)
    (heights : CountableHeights F α) (β : O) (pos : 0 < β)
    (hb : Order.succ β < α) : Surjects (Cond F T) (Index ℵ₁) β.ToType := by
  choose list hl using list_node F β pos
  let j := Order.succ β
  let graph (i : Index ℵ₁ × ℕ) (y : β.ToType) (p : Cond F T) :=
    ∃ x ∈ F.nodes p.plan.gens j, F.height x = i.1.toOrd.val ∧ list x i.2 = y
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
  have hits (p : Cond F T) (y) : ∃ q ≤ p, ∃ i, graph i y q := by
    obtain ⟨q,hq,x,hx,mem⟩ := cover_ord T models β hb.le y p
    have props : x.Countable ∧ F.height x < (ℵ₁ : Cardinal.{0}).ord := by
      obtain ⟨g,hg,ha,rfl⟩ := hx
      obtain ⟨cnt,_,_,_,shape⟩ := q.good.gen _ hg
      exact ⟨cnt.mono inter_subset_left,heights _ hb _ (shape _ ha)⟩
    obtain ⟨n,hn⟩ := hl x props.1 y mem
    let δ : Index ℵ₁ := Ordinal.ToType.mk ⟨_,props.2⟩
    exact ⟨q,hq,(δ,n),x,hx,by simp [δ,Ordinal.ToType.toOrd],hn⟩
  let _ := Continuum.Index.nonempty aleph0_lt_aleph_one.le
  apply (from_partial (Ordinal.ToType.mk ⟨0,pos⟩) graph down single hits).reindex
  rw [mk_ord_toType]
  exact prod aleph0_lt_aleph_one.le (mk_ord_toType _).le (mk_nat.le.trans aleph0_lt_aleph_one.le)

/-- Ground ordinals μ and θ satisfy the Boolean criteria for being
the first and second uncountable cardinals after forcing. -/
structure SecondUncountable (P : Type) [Preorder P] (θ : Cardinal.{0}) : Prop where
  larger : ℵ₁ < θ
  first : Preserved P ℵ₁
  firstRegular : RegularIn ℵ₁ P
  second : Preserved P θ
  secondRegular : RegularIn θ P
  collapse : ∀ β : O, 0 < β → β < θ.ord → Surjects P (Index ℵ₁) β.ToType

theorem identify (T : Presentation F θ.ord) (models : Rich F θ.ord)
    (heights : CountableHeights F θ.ord)
    (reg : θ.IsRegular) (lt : ℵ₁ < θ) (cc : CC F θ.ord θ) :
    SecondUncountable (Cond F T) θ ∧ ∀ κ ≥ θ, Preserved (Cond F T) κ := by
  have inf := aleph0_lt_aleph_one.trans lt
  have mu := regular_mu T models
  have above {κ} (h : θ ≤ κ) := preserved_above reg inf (T.chain cc) h
  exact ⟨⟨lt,preserved_of_regular mu,mu,above le_rfl,reg_of_cc reg inf le_rfl (T.chain cc),
    fun β pos hb => collapse_at T models heights β pos ((isSuccLimit_ord inf.le).succ_lt hb)⟩,
    fun _ le => above le⟩

/-- No intervening ground cardinal survives, in exactly the same
`Preserved` semantics as the assertions for μ and θ. -/
theorem SecondUncountable.no_between [Nonempty P] (s : SecondUncountable P θ)
    (h : ℵ₁ < κ) (lt : κ < θ) : ¬ Preserved P κ := by
  have hk : 0 < κ.ord := by
    exact lt_ord.mpr (by simpa using (aleph0_pos.trans (aleph0_lt_aleph_one.trans h)))
  obtain ⟨f,hf⟩ := s.collapse κ.ord hk (ord_lt_ord.mpr lt)
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  intro pres
  exact pres _ (ord_lt_ord.mpr h) p f (hf p).1
    (fun q _ => (hf q).2.1) (hf p).2.2

end
end Moore.Iteration


