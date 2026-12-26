import Moore.Iteration

/-!
# The limit master condition lemma

The reduction to a smaller prefix works directly for dense sets in the
product with an arbitrary ground poset. Prefix predensity is used for the
same product. This avoids the auxiliary passage to a generic extension
in the proof of the limit step.
-/

namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B]
variable (F : Language A L W B)

structure InternalPlan (M : Set A) (p : Plan A L) : Prop where
  gens : F.Internal M p.gens
  activity : ∀ k, p.data k ≠ blank → ∃ i, F.obj i ∈ M ∧ k = Order.succ i
  dec : ∀ k x a, (x,a) ∈ (p.data k).dec → a ∈ F.proj M k

def bare (e : Finset (Gen A)) : Plan A L := ⟨e,fun _ => blank⟩

theorem good_bare {α : O} {e : Finset (Gen A)}
    (hg : ∀ g ∈ e, Legal F α g) (hc : ∀ k ≤ α, F.Chain k (F.nodes e k)) :
    Good F α (bare e) :=
  ⟨hg,⟨∅,by simp,fun _ _ => rfl⟩,hc,typed_blank F,fun k h w _ => check_blank F (hc k h) w⟩

theorem bare_weaker {α : O} {e : Finset (Gen A)} {p : Plan A L}
    (h : ∀ k ≤ α, F.nodes e k ⊆ F.nodes p.gens k) :
    Through F α p (bare e) :=
  fun k hk => ⟨h k hk,en_blank _,fun _ _ => mv_blank _ _ _ _⟩

/-- One extends a condition from inside M by adjoining just the trace
of M. This can be done at any stage, regardless of the induction. -/
theorem add_master (hF : Persistent F) {α : O} {M : Set A} (hm : F.Model M)
    (cnt : M.Countable) (shapeM : ∀ k ≤ α, F.active M k → F.shape k (F.proj M k))
    {p : Plan A L} (hp : Good F α p) (ip : InternalPlan F M p) :
    ∃ q, Good F α q ∧ Through F α q p ∧ Contains F M α q ∧ q.data = p.data := by
  classical
  let m : Gen A := ⟨α,M⟩
  obtain ⟨e,he,hen⟩ := cut_family F {m} α (by
    intro g hg
    obtain rfl := Finset.mem_singleton.mp hg
    exact ⟨cnt,fun k hk => shapeM _ hk.1 hk.2⟩)
  let q : Plan A L := ⟨e ∪ p.gens, p.data⟩
  have hn (k) (hk : k ≤ α) : F.nodes q.gens k = F.nodes {m} k ∪ F.nodes p.gens k := by
    unfold q
    rw [F.nodes_union, hen _ hk]
  have mem (k) (hk : k ≤ α) (ha : F.active M k) : F.proj M k ∈ F.nodes {m} k :=
    ⟨m,Finset.mem_singleton_self m,⟨hk,ha⟩,rfl⟩
  have inc : Through F α q p := by
    intro k hk
    refine ⟨?_,en_self _,fun _ _ => le_rfl⟩
    rw [hn _ hk]
    exact Set.subset_union_right
  have constM {x k} (hx : x ∈ F.nodes {m} k) : F.active M k ∧ x = F.proj M k := by
    obtain ⟨g,hg,hgk,rfl⟩ := hx
    obtain rfl := Finset.mem_singleton.mp hg
    exact ⟨hgk.2,rfl⟩
  have conditions (k) (hk : k ≤ α) (d : Payload A B)
      (hv : F.Valid k (F.nodes p.gens k) d)
      (hdec : ∀ x a, (x,a) ∈ d.dec → a ∈ F.proj M k) :
      F.Valid k (F.nodes q.gens k) d := by
    rw [hn _ hk]
    by_cases h : F.active M k
    · apply F.append_above hv _ (mem _ hk h)
        (fun _ hx => (F.internal_node hm ip.gens hx).2) _ hdec
      · exact fun _ hx _ hy => Or.inl ((constM hx).2.trans (constM hy).2.symm)
      · intro x hx hl
        rw [(constM hx).2] at hl
        exact False.elim (lt_irrefl _ hl.1)
    · have hem : F.nodes {m} k = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => h (constM hx).1)
      rw [hem,Set.empty_union]
      exact hv
  refine ⟨q,⟨?_,hp.data,?_,hp.typed,?_⟩,inc,?_,rfl⟩
  · intro g hg
    exact (Finset.mem_union.mp hg).elim (he g) (hp.gen g)
  · intro k hk
    have hv : F.Valid k (F.nodes p.gens k) (Payload.blank (B := B)) :=
      ⟨hp.chain k hk, Set.finite_empty, Set.finite_empty, by simp [Payload.blank],
        by simp [Payload.blank], by simp [Payload.blank], by simp [Payload.blank]⟩
    exact (conditions k hk _ hv (by simp [Payload.blank])).chain
  · intro k hk w hw
    have hv := hp.valid k hk w (persist F hF inc hk hw)
    exact ⟨hv.1,conditions _ hk _ hv.2 (ip.dec k)⟩
  · intro k hk ha
    rw [hn k hk]
    exact Or.inl (mem k hk ha)

theorem joint_above {k : O} {q r : Plan A L} {m : Set A}
    (hq : F.Chain k (F.nodes q.gens k)) (hr : F.Chain k (F.nodes r.gens k))
    (hqd : q.data k = blank)
    (hm : m ∈ F.nodes q.gens k)
    (hl : ∀ x ∈ F.nodes r.gens k, F.Below k x m)
    (hc : ∀ x ∈ F.nodes q.gens k, F.Below k x m → x ∈ F.nodes r.gens k)
    (hd : ∀ x a, (x,a) ∈ (r.data k).dec → a ∈ m) :
    Joint F k q r (r.data k) := by
  have hv : F.Valid k (F.nodes r.gens k) (Payload.blank (B := B)) :=
    ⟨hr,Set.finite_empty,Set.finite_empty,by simp [Payload.blank],
      by simp [Payload.blank],by simp [Payload.blank],by simp [Payload.blank]⟩
  refine ⟨Or.inr rfl,⟨by rw [hqd]; exact en_blank _,en_self _⟩,
    (F.append_above hv hq hm hl hc (by simp [Payload.blank])).chain,?_⟩
  intro w _ hw
  rw [hqd]
  exact ⟨⟨hw.1,F.append_above hw.2 hq hm hl hc hd⟩,mv_blank _ _ _ _,mv_self _ _ _ _⟩

/-- The finite-cut reduction with syntactic labels. The bare condition is
constructed before the choice of the internal extension r. -/
theorem limit_reduction (hF : Persistent F) {α γ : O} {M : Set A} (hm : F.Model M)
    (cut : F.LimitCut M α γ) {q : Plan A L} (hq : Good F α q) (master : Contains F M α q) :
    ∃ β < α, F.obj β ∈ M ∧ ∃ e, F.Internal M e ∧ Good F α (bare e) ∧ Through F α q (bare e) ∧
      ∀ r, Good F α r → InternalPlan F M r → Through F α r (bare e) →
        Compatible F β q r → Compatible F α q r := by
  obtain ⟨s,hs,off⟩ := hq.data
  obtain ⟨β,e,cap⟩ := F.finite_cut hm cut q.gens (fun g hg => (hq.gen g hg).1)
    (hq.chain γ cut.le) (master _ cut.le (F.limit_active cut)) s (fun k hk => (hs k hk).2)
  have hβ := cap.lt.trans_le cut.le
  refine ⟨β,hβ,cap.inside,e,cap.internal,good_bare F ?_ ?_,
    bare_weaker F (fun k _ => cap.included k),?_⟩
  · intro g hg
    obtain ⟨a,ha,hag,rfl⟩ := cap.trimmed g hg
    exact legal_trim F (hq.gen a ha).1 (hq.gen a ha).2.2.2.2 cut.le hag
  · intro k hk x hx y hy
    exact hq.chain k hk (cap.included k hx) (cap.included k hy)
  intro r hr ir hre hcomp
  obtain ⟨p,hp,hpq,hpr⟩ := hcomp
  obtain ⟨u,hu,huq,hur,_⟩ := paste F hF hβ.le hq hr hp hpq hpr (by
    intro k hb hk
    by_cases ha : F.active M k
    · have hqd := off k (cap.quiet k hb (F.active_le_cut cut hk ha))
      exact ⟨r.data k, joint_above F (hq.chain k hk) (hr.chain k hk) hqd (master k hk ha)
        (fun _ hx => (F.internal_node hm ir.gens hx).2)
        (fun x hx hl => (hre k hk).1 (cap.covers k hb hk ha x hx hl)) (ir.dec k)⟩
    · have hrd : r.data k = blank := by
        by_contra h
        obtain ⟨i, hi, rfl⟩ := ir.activity k h
        exact ha (F.active_succ hi)
      have hem : F.nodes r.gens k = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => ha (F.internal_node hm ir.gens hx).1)
      exact ⟨q.data k,joint_left F (hq.chain k hk) (hem ▸ Set.empty_subset _) hrd⟩)
  exact ⟨u,hu,huq,hur⟩


/-- Construct the limit cut from ordinal closure of the model. -/
theorem has_cut {α : O} {M : Set A} (hα : 0 < α)
    (lim : ∀ b < α, Order.succ b < α) (z : F.obj 0 ∈ M)
    (succ : ∀ b < α, F.obj b ∈ M → F.obj (Order.succ b) ∈ M) :
    ∃ γ, F.LimitCut M α γ := by
  let S := {h | h ≤ α ∧ ∀ a < α, F.obj a ∈ M → a < h}
  have ne : S.Nonempty := ⟨α,le_rfl,fun a ha _ => ha⟩
  let γ := wellFounded_lt.min S ne
  have hγ : γ ∈ S := wellFounded_lt.min_mem S ne
  refine ⟨γ,hγ.2 0 hα z,hγ.1,fun {a} ha h => hγ.2 _ h ha,?_⟩
  intro b hb
  have hex : ∃ a < α, F.obj a ∈ M ∧ b ≤ a := by
    by_contra! H
    have hbS : b ∈ S := ⟨hb.le.trans hγ.1, fun a ha h => H a ha h⟩
    exact hb.not_ge (WellFoundedLT.min_le hbS)
  obtain ⟨a,ha,hma,hba⟩ := hex
  exact ⟨Order.succ a,succ a ha hma,hba.trans_lt (Order.lt_succ a),
    hγ.2 _ (lim _ ha) (succ a ha hma)⟩

variable {U : Type*} [Preorder U]
abbrev DenseFamily (A : Type u) (L : Type v) (U : Type*) := Plan A L → U → Prop

def Dense (α : O) (D : DenseFamily A L U) : Prop :=
  ∀ p, Good F α p → ∀ s, ∃ r t, Good F α r ∧ Through F α r p ∧ t ≤ s ∧ D r t

/-- A witness for a product entry below e with compatible prefix.
The stronger prefix p is kept as an argument to simplify reflection. -/
def Witness (α β : O) (e : Plan A L) (D : DenseFamily A L U)
    (p : Plan A L) (t : U) (r : Plan A L) : Prop :=
  Good F α r ∧ Through F α r e ∧ Through F β p r ∧ D r t

def Project (α β : O) (e : Plan A L) (D : DenseFamily A L U) : DenseFamily A L U :=
  fun p t => Good F β p ∧ (¬ Compatible F β p e ∨ ∃ r, Witness F α β e D p t r)

theorem project_dense (hF : Persistent F) {α β : O} (hb : β ≤ α)
    {e : Plan A L} (he : Good F α e) {D : DenseFamily A L U} (hd : Dense F α D) :
    Dense F β (Project F α β e D) := by
  intro p hp s
  by_cases h : Compatible F β p e
  · obtain ⟨v,hv,hvp,hve⟩ := h
    obtain ⟨u,hu,hue,huv⟩ := reduction F hF hb he hv hve
    obtain ⟨r,t,hr,hru,ht,dr⟩ := hd u hu s
    obtain ⟨w,hw,hwr,_⟩ := restrict F hF hb hr
    have hwv := through_trans F hF hwr (through_trans F hF (through_shrink F hb hru) huv)
    exact ⟨w,t,hw,through_trans F hF hwv hvp,ht,hw,
      Or.inr ⟨r,hr,through_trans F hF hru hue,hwr,dr⟩⟩
  · exact ⟨p,s,hp,through_self F β p,le_rfl,hp,Or.inl h⟩

/-- The elementary-set consequences needed for the product. In the
application, the three predicates are membership in M on the displayed
sorts. `project` is definable closure, and `reflect` is existential
elementarity for a fixed formula in the indicated parameters. -/
structure Elementary (M : Set A) (U : Type*) where
  knows : Plan A L → Prop
  knowsU : U → Prop
  knowsD : DenseFamily A L U → Prop
  model : F.Model M
  unpack : ∀ α r, Good F α r → knows r → InternalPlan F M r
  pack : ∀ e, F.Internal M e → knows (bare e)
  project : ∀ α β e D, F.obj α ∈ M → F.obj β ∈ M → knows e → knowsD D →
    knowsD (Project F α β e D)
  reflect : ∀ α β e D p t, F.obj α ∈ M → F.obj β ∈ M →
    knows e → knowsD D → knows p → knowsU t →
    (∃ r, Witness F α β e D p t r) → ∃ r, knows r ∧ Witness F α β e D p t r

/-- Product master assertion, uniformly for all conditions containing
the designated trace. These conditions are closed under strengthening. -/
def Master {M : Set A} (N : Elementary F M U) (α : O) : Prop :=
  ∀ q, Good F α q → Contains F M α q → ∀ D, N.knowsD D → Dense F α D →
    ∀ s : U, ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F α r ∧ D r t ∧
      Compatible F α q r ∧ ∃ z, z ≤ s ∧ z ≤ t

/-- Limit induction on the product master assertion. No ccc hypothesis
at the limit is needed separately, because the induction hypothesis
is for the same product at every earlier stage in M. -/
theorem limit_master (hF : Persistent F) {α : O} {M : Set A}
    (N : Elementary F M U) (hα : 0 < α) (lim : ∀ b < α, Order.succ b < α)
    (z : F.obj 0 ∈ M) (succ : ∀ b < α, F.obj b ∈ M → F.obj (Order.succ b) ∈ M)
    (ha : F.obj α ∈ M)
    (ih : ∀ β < α, F.obj β ∈ M → Master F N β) : Master F N α := by
  intro q hq mq D nd hd s
  obtain ⟨γ,hγ⟩ := has_cut F hα lim z succ
  obtain ⟨β,hb,nb,e,ie,he,hqe,reduce⟩ := limit_reduction F hF N.model hγ hq mq
  obtain ⟨p,hp,hpq,_⟩ := restrict F hF hb.le hq
  have mp := contains_mono F hpq (M := M) (fun k hk => mq k (hk.trans hb.le))
  have ne := N.pack e ie
  obtain ⟨v,t,nv,nt,_,hvt,⟨u,hu,hup,huv⟩,hst⟩ := ih β hb nb p hp mp _
    (N.project _ _ _ _ ha nb ne nd) (project_dense F hF hb.le he hd) s
  have huq := through_trans F hF hup hpq
  have hve : Compatible F β v (bare e) :=
    ⟨u,hu,huv,through_trans F hF huq (through_shrink F hb.le hqe)⟩
  obtain ⟨r,nr,hr,hre,hvr,dr⟩ := N.reflect _ _ _ _ _ _ ha nb ne nd nv nt
    (hvt.2.resolve_left (fun h => h hve))
  exact ⟨r,t,nr,nt,hr,dr,reduce r hr (N.unpack α r hr nr) hre
    ⟨u,hu,huq,through_trans F hF huv hvr⟩,hst⟩

end Moore.Iteration

