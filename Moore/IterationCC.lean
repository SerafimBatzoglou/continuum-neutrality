import Moore.ChainCondition
import Moore.Iteration

/-!
# Chain conditions for the presentations with prefix-dependent tests

The top-stage proof uses countability of each full ordinal support. At
lower limits there are few possible finite families of traces. Neither
argument assumes a bound on the number of names in the extra data.
-/

namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame Cardinal Set

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ a : Cardinal.{0}}
variable (F : Language A L W B)

def Support (p : Plan A L) : Set O :=
  {k | (F.nodes p.gens k).Nonempty ∨ p.data k ≠ blank}

theorem support_countable {α : O} {p : Plan A L} (hp : Good F α p) :
    (Support F p).Countable := by
  obtain ⟨s,_,hs⟩ := hp.data
  have cnt : (⋃ g ∈ (p.gens : Set (Gen A)), {k | F.active g.body k}).Countable :=
    p.gens.finite_toSet.countable.biUnion fun g hg => F.active_countable (hp.gen g hg).1
  apply (cnt.union s.finite_toSet.countable).mono
  rintro k (⟨x,g,hg,ha,_⟩|hd)
  · exact Or.inl (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,ha.2⟩⟩)
  · exact Or.inr (by_contra fun h => hd (hs k h))

theorem not_active_top (hreg : θ.IsRegular) (hθ : ℵ₀ < θ)
    {x : Set A} (cnt : x.Countable) : ¬ F.active x θ.ord := by
  intro hx
  let J := θ.ord.ToType
  let level : J → O := fun i => (Ordinal.ToType.mk.symm i).val
  have inj : Function.Injective level :=
    Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective
  let t := level ⁻¹' (F.obj ⁻¹' x)
  have ht : #t ≤ ℵ₀ := mk_le_aleph0_iff.mpr ((cnt.preimage F.ord_inj).preimage inj)
  have co : IsCofinal t := by
    intro i
    obtain ⟨a,ha,hia,haθ⟩ := hx.2 (level i) (Ordinal.ToType.mk.symm i).property
    let j : J := Ordinal.ToType.mk ⟨a,haθ⟩
    have he : level j = a := by simp [level,j]
    rw [← he] at ha hia
    exact ⟨j,ha,Ordinal.ToType.mk.symm.le_iff_le.mp hia⟩
  have le := Order.cof_le co
  rw [Ordinal.cof_toType,hreg.cof_ord] at le
  exact hθ.not_ge (le.trans ht)

theorem no_top (hreg : θ.IsRegular) (hθ : ℵ₀ < θ)
    {p : Plan A L} (hp : Good F θ.ord p) : θ.ord ∉ Support F p := by
  rintro (⟨x,g,hg,ha,_⟩ | hd)
  · exact not_active_top F hreg hθ (hp.gen g hg).1 ha.2
  · obtain ⟨s,hs,off⟩ := hp.data
    have h : θ.ord ∈ s := by_contra fun h => hd (off _ h)
    obtain ⟨i,hi⟩ := (hs _ h).2
    have lt : i < θ.ord := hi.symm ▸ Order.lt_succ i
    exact ((isSuccLimit_ord hθ.le).succ_lt lt).ne hi.symm

theorem off_support {p : Plan A L} {k : O} (h : k ∉ Support F p) :
    F.nodes p.gens k = ∅ ∧ p.data k = blank := by
  exact ⟨Set.eq_empty_of_forall_notMem (fun x hx => h (Or.inl ⟨x,hx⟩)),
    by_contra fun hd => h (Or.inr hd)⟩

theorem disjoint_tails (hF : Persistent F) {α β : O} (hb : β ≤ α)
    {p q : Plan A L} (hp : Good F α p) (hq : Good F α q)
    (hc : Compatible F β p q)
    (h : ∀ k ∈ Support F p ∩ Support F q, k ≤ α → k ≤ β) : Compatible F α p q := by
  obtain ⟨v,hv,hvp,hvq⟩ := hc
  obtain ⟨u,hu,hup,huq,_⟩ := paste F hF hb hp hq hv hvp hvq (by
    intro k hk ha
    by_cases hqk : k ∈ Support F q
    · obtain ⟨hem,hd⟩ := off_support F (p := p)
        (fun hpk => hk.not_ge (h k ⟨hpk,hqk⟩ ha))
      exact ⟨q.data k,joint_symm F (joint_left F (hq.chain k ha) (hem ▸ empty_subset _) hd)⟩
    · obtain ⟨hem,hd⟩ := off_support F hqk
      exact ⟨p.data k,joint_left F (hp.chain k ha) (hem ▸ empty_subset _) hd⟩)
  exact ⟨u,hu,hup,huq⟩

def CC (α : O) (κ : Cardinal.{0}) : Prop :=
  ∀ (I : Type), κ ≤ #I → ∀ p : I → Plan A L, (∀ i, Good F α (p i)) →
    ∃ i j, i ≠ j ∧ Compatible F α (p i) (p j)

/-- Use a prefix chain condition by taking honest restrictions. -/
theorem prefix_cc (hF : Persistent F) {α β : O} (hb : β ≤ α)
    (hcc : CC F β θ) {I : Type} (big : θ ≤ #I)
    (p : I → Plan A L) (hp : ∀ i, Good F α (p i)) :
    ∃ i j, i ≠ j ∧ Compatible F β (p i) (p j) := by
  choose r hr hrp _ using fun i => restrict F hF hb (hp i)
  obtain ⟨i,j,ne,w,hw,hwi,hwj⟩ := hcc I big r hr
  exact ⟨i,j,ne,w,hw,through_trans F hF hwi (hrp i),through_trans F hF hwj (hrp j)⟩

/-- The θ-cc for the actual trace order. Any earlier cc bound at most θ
suffices. No disjoint-tail hypothesis occurs in the statement. -/
theorem theta_cc (hF : Persistent F) (hreg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (ih : ∀ β < θ.ord, ∃ ν ≤ θ, CC F β ν) : CC F θ.ord θ := by
  intro I big p hp
  let P := {q : Plan A L // Good F θ.ord q}
  refine ChainCondition.top_cc (P := P) hreg hθ hpow
    (fun q => Support F q.val) (fun q => support_countable F q.property)
    (fun β u v => Compatible F β u.val v.val)
    (fun u v => Compatible F θ.ord u.val v.val) ?_ ?_ big (fun i => ⟨p i,hp i⟩)
  · intro β hb J hj q
    obtain ⟨ν,hν,cc⟩ := ih β hb
    exact prefix_cc F hF hb.le cc (hν.trans hj) _ (fun j => (q j).property)
  intro β hb u v hc hover
  apply disjoint_tails F hF hb.le u.property v.property hc
  intro k hk ha
  rcases ha.eq_or_lt with rfl | lt
  · exact False.elim (no_top F hreg (aleph0_lt_aleph_one.trans hθ) u.property hk.1)
  exact hover k hk lt


section LowerLimits

variable {V : Type}

/-- Thinning a large family by a small code. -/
theorem thin {I C : Type} (reg : a.IsRegular) (big : a ≤ #I)
    (small : #C < a) (code : I → C) :
    ∃ t : Set I, a ≤ #t ∧ ∀ i ∈ t, ∀ j ∈ t, code i = code j := by
  let fiber := fun c : C => {i | code i = c}
  suffices ∃ c, a ≤ #(fiber c) by
    obtain ⟨c,hc⟩ := this
    exact ⟨fiber c,hc,fun _ hi _ hj => Eq.trans hi (Eq.symm hj)⟩
  by_contra! no
  have le := ChainCondition.small_union (f := fiber) reg small no
  have eq : (⋃ c, fiber c) = Set.univ := by
    ext i
    exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨code i,rfl⟩⟩
  rw [eq,mk_univ] at le
  exact le.not_ge big

/-- Codes for finite families of generators through α. Their bodies are
nonempty by activity. A sequence of indices in H_α therefore suffices.
The ℕ summand allows a single cardinal estimate also for finite codes. -/
abbrev GenCode (α : O) (V : Type) := ((Order.succ α).ToType × (ℕ → V)) ⊕ ℕ

noncomputable def decodeGen (α : O) (listH : V → A) : GenCode α V → Gen A
  | .inl (j,t) => ⟨(Ordinal.ToType.mk.symm j).val,range (listH ∘ t)⟩
  | .inr _ => ⟨0,∅⟩

theorem code_gen {α : O} (listH : V → A) (covers : F.H α ⊆ range listH)
    {g : Gen A} (hg : Legal F α g) : ∃ c, decodeGen α listH c = g := by
  obtain ⟨cnt,ht,ha,sub,_⟩ := hg
  obtain ⟨b,hb,_⟩ := ha.2.2 0 ha.2.1
  obtain ⟨t,ht'⟩ := cnt.exists_eq_range ⟨_,hb⟩
  have ex (i : ℕ) : ∃ v, listH v = t i := by
    apply covers
    apply F.nested ht
    apply sub
    rw [ht']
    exact mem_range_self i
  choose f hf using ex
  have eq : listH ∘ f = t := funext hf
  refine ⟨Sum.inl (Ordinal.ToType.mk ⟨g.top,Order.lt_succ_iff.mpr ht⟩,f),?_⟩
  simp only [decodeGen,OrderIso.symm_apply_apply,eq,← ht']

theorem code_gens [DecidableEq (Gen A)] {α : O} (listH : V → A)
    (covers : F.H α ⊆ range listH)
    (s : Finset (Gen A)) (hs : ∀ g ∈ s, Legal F α g) :
    ∃ c : Finset (GenCode α V), c.image (decodeGen α listH) = s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.image_empty _⟩
  | @insert g s _ ih =>
    obtain ⟨c,hc⟩ := ih (fun t ht => hs _ (Finset.mem_insert_of_mem ht))
    obtain ⟨i,hi⟩ := code_gen F listH covers (hs _ (Finset.mem_insert_self ..))
    exact ⟨insert i c,by rw [Finset.image_insert, hi, hc]⟩

theorem few_codes {α : O} (ha : ℵ₀ < a) (low : α < a.ord) (size : #V ^ ℵ₀ < a) :
    #(Finset (GenCode α V) × α.ToType) < a := by
  have hgen : #(GenCode α V) < a := by
    unfold GenCode
    rw [mk_sum,mk_prod,mk_arrow,mk_nat,mk_toType]
    simp only [lift_id]
    exact add_lt_of_lt ha.le (mul_lt_of_lt ha.le
      (lt_ord.mp ((isSuccLimit_ord ha.le).succ_lt low)) size) ha
  rw [mk_prod,mk_finset_of_infinite,mk_toType,lift_id,lift_id]
  exact mul_lt_of_lt ha.le hgen (lt_ord.mp low)

/-- A finite set of successor labels is bounded below any positive
limit, including limits of countable cofinality. -/
theorem bound_data {α : O} (lim : Order.IsSuccLimit α) {p : Plan A L}
    (hp : Good F α p) : ∃ b < α, ∀ k, b < k → k ≤ α → p.data k = blank := by
  obtain ⟨s,hs,off⟩ := hp.data
  obtain ⟨b,hb,quiet⟩ := Frame.finite_tail (γ := α) lim.bot_lt s (fun t k => k ≠ t) (by
    intro t ht
    obtain ⟨le,i,rfl⟩ := hs t ht
    exact ⟨_,lim.succ_lt ((Order.lt_succ i).trans_le le),fun _ h _ => h.ne'⟩)
  exact ⟨b,hb,fun k hk ha => off k (fun h => quiet k hk ha k h rfl)⟩

/-- At a smaller limit, thin to one finite generating family and a
common bound on the finitely supported data. A common prefix strengthening
then suffices. No constraint on cof(α) is used. -/
theorem limit_cc (hF : Persistent F) {α : O} (lim : Order.IsSuccLimit α)
    (reg : a.IsRegular) (ha : ℵ₀ < a) (low : α < a.ord)
    (listH : V → A) (covers : F.H α ⊆ range listH) (size : #V ^ ℵ₀ < a)
    (ih : ∀ β < α, ∃ ν ≤ a, CC F β ν) : CC F α a := by
  classical
  intro I big p hp
  choose c hc using fun i => code_gens F listH covers _ (hp i).gen
  choose b hb off using fun i => bound_data F lim (hp i)
  let index (i : I) := (c i,Ordinal.ToType.mk (o := α) ⟨b i,hb i⟩)
  obtain ⟨t,ht,eq⟩ := thin reg big (few_codes ha low size) index
  obtain ⟨u⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans ha).trans_le ht).ne'
  let β := b u.val
  have hβ : β < α := hb _
  have ub (j : t) : β = b j.val := by
    have h := congrArg Prod.snd (eq u.val u.property j.val j.property)
    exact congrArg Subtype.val (Ordinal.ToType.mk.injective h)
  obtain ⟨ν,hν,cc⟩ := ih β hβ
  obtain ⟨i,j,hne,v,hv,hvi,hvj⟩ := prefix_cc F hF hβ.le cc (hν.trans ht)
    (fun k : t => p k.val) (fun k => hp k.val)
  have same : (p j.val).gens = (p i.val).gens := by
    rw [← hc,← hc]
    exact congrArg (fun x => x.1.image (decodeGen α listH)) (eq j.val j.property i.val i.property)
  obtain ⟨w,hw,hwi,hwj,_⟩ := paste F hF hβ.le (hp i.val) (hp j.val) hv hvi hvj (by
    intro k hk ha'
    exact ⟨(p i.val).data k,joint_left F ((hp i.val).chain _ ha') (by rw [same])
      (off j.val k ((ub j).symm ▸ hk) ha')⟩)
  exact ⟨i.val,j.val,fun h => hne (Subtype.ext h),w,hw,hwi,hwj⟩

end LowerLimits


/-- Bounded support implies actual membership in the corresponding
prefix, without replacing the condition by an equivalent one. -/
theorem at_prefix {α β : O} (hb : β ≤ α) {p : Plan A L} (hp : Good F α p)
    (h : ∀ k ∈ Support F p, k ≤ β) : Good F β p := by
  classical
  refine ⟨?_,?_,fun k hk => hp.chain k (hk.trans hb),hp.typed,
    fun k hk => hp.valid k (hk.trans hb)⟩
  · intro g hg
    obtain ⟨cnt,_,ht,rest⟩ := hp.gen _ hg
    exact ⟨cnt,h _ (Or.inl ⟨_,g,hg,ht,rfl⟩),ht,rest⟩
  · obtain ⟨s,hs,off⟩ := hp.data
    refine ⟨s.filter (· ≤ β),?_,?_⟩
    · intro k hk
      obtain ⟨hin,hk⟩ := Finset.mem_filter.mp hk
      exact ⟨hk,(hs k hin).2⟩
    · intro k hk
      by_contra hd
      exact hk (Finset.mem_filter.mpr ⟨by_contra fun hn => hd (off k hn),h k (Or.inr hd)⟩)

theorem above_empty {α k : O} {p : Plan A L} (hp : Good F α p) (hk : α < k) :
    F.nodes p.gens k = ∅ ∧ p.data k = blank := by
  obtain ⟨s,hs,off⟩ := hp.data
  refine ⟨?_,off k (fun h => hk.not_ge (hs k h).1)⟩
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨g,hg,ha,_⟩
  exact hk.not_ge (ha.1.trans (hp.gen g hg).2.1)

theorem include_prefix {α β : O} (hb : β ≤ α) {p : Plan A L} (hp : Good F β p) :
    Good F α p := by
  refine ⟨?_,?_,?_,hp.typed,?_⟩
  · intro g hg
    obtain ⟨cnt,ht,h⟩ := hp.gen g hg
    exact ⟨cnt,ht.trans hb,h⟩
  · obtain ⟨s,hs,off⟩ := hp.data
    exact ⟨s,fun k hk => ⟨(hs k hk).1.trans hb,(hs k hk).2⟩,off⟩
  · intro k _
    rcases le_or_gt k β with h|h
    · exact hp.chain k h
    rw [(above_empty F hp h).1]
    exact fun _ h => False.elim h
  · intro k _ w hw
    rcases le_or_gt k β with h|h
    · exact hp.valid k h w hw
    rw [(above_empty F hp h).1,(above_empty F hp h).2]
    exact check_blank F (fun _ h => False.elim h) w

theorem through_prefix {α β : O} {p q : Plan A L}
    (hq : Good F β q) (h : Through F β p q) : Through F α p q := by
  intro k _
  rcases le_or_gt k β with hk|hk
  · exact h k hk
  obtain ⟨n,d⟩ := above_empty F hq hk
  unfold Step
  rw [n,d]
  exact ⟨empty_subset _,en_blank _,fun _ _ => mv_blank _ _ _ _⟩

/-- All rows of a nice name on a small index set are in one bounded
prefix. Each row is represented by a pairwise incompatible indexed
family. In particular one may take a single code for the real and the
ladder table together. -/
theorem bounded_names (hreg : θ.IsRegular) (hθ : ℵ₀ < θ) (cc : CC F θ.ord θ)
    {X : Type} (size : #X < θ) {I : X → Type} (p : ∀ x, I x → Plan A L)
    (hp : ∀ x i, Good F θ.ord (p x i))
    (anti : ∀ x i j, i ≠ j → ¬ Compatible F θ.ord (p x i) (p x j)) :
    ∃ β < θ.ord, ∀ x i, Good F β (p x i) := by
  let J := θ.ord.ToType
  let level : J → O := fun i => (Ordinal.ToType.mk.symm i).val
  have inj : Function.Injective level :=
    Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective
  let t := fun x i => level ⁻¹' Support F (p x i)
  have small (x) : #(I x) < θ := by
    by_contra! h
    obtain ⟨i,j,ne,c⟩ := cc _ h (p x) (hp x)
    exact anti _ _ _ ne c
  have s : #(⋃ x, ⋃ i, t x i) < θ :=
    ChainCondition.small_union hreg size fun x =>
      ChainCondition.small_union hreg (small x) fun i =>
        (mk_le_aleph0_iff.mpr ((support_countable F (hp x i)).preimage inj)).trans_lt hθ
  have co : ¬ IsCofinal (⋃ x, ⋃ i, t x i) := by
    intro h
    have le := Order.cof_le h
    rw [Ordinal.cof_toType,hreg.cof_ord] at le
    exact s.not_ge le
  unfold IsCofinal at co
  push Not at co
  obtain ⟨b,hb⟩ := co
  have below : level b < θ.ord := (Ordinal.ToType.mk.symm b).property
  refine ⟨level b,below,fun x i => at_prefix F below.le (hp x i) ?_⟩
  intro k hk
  have hlt : k < θ.ord := by
    rcases lt_trichotomy k θ.ord with h|h|h
    · exact h
    · exact False.elim (no_top F hreg hθ (hp x i) (h ▸ hk))
    obtain ⟨n,d⟩ := above_empty F (hp x i) h
    exact False.elim (hk.elim (fun h' => not_nonempty_iff_eq_empty.mpr n h') (fun h' => h' d))
  let a : J := Ordinal.ToType.mk ⟨k,hlt⟩
  have hka : level a = k := by simp [level,a]
  have ha : a ∈ t x i := by
    change level a ∈ Support F (p x i)
    rw [hka]
    exact hk
  have lt := hb a (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨i,ha⟩⟩)
  rw [← hka]
  exact (Ordinal.ToType.mk.symm.strictMono lt).le

end Moore.Iteration

