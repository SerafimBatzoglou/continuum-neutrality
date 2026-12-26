import Moore.IterationCC

/-!
# From the chain condition for prefix and block to the whole iteration

At a successor, conditions with the same finite generating family need
no further thinning by decorations or tests. With an unchanged chain,
both kinds of label sets can be united. The external successor input
is the chain condition for the prefix followed by the block alone.
-/

namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame Cardinal Set

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ a : Cardinal.{0}}
variable (F : Language A L W B)

/-- The block over the prefix, omitting the new side condition entirely. -/
def BlockCC (i : O) (κ : Cardinal.{0}) : Prop :=
  ∀ (I : Type), κ ≤ #I → ∀ p : I → Plan A L, (∀ j, Good F i (p j)) →
    ∀ b : I → Option L,
    (∀ j w, F.admits (Order.succ i) w (p j) → F.allowed (Order.succ i) w (b j)) →
    ∃ j l, j ≠ l ∧ ∃ r, Good F i r ∧ Through F i r (p j) ∧ Through F i r (p l) ∧
      ∃ d, ∀ w, F.admits (Order.succ i) w r → F.allowed (Order.succ i) w d ∧
        F.block (Order.succ i) w d ≤ F.block (Order.succ i) w (b j) ∧
        F.block (Order.succ i) w d ≤ F.block (Order.succ i) w (b l)

def combine (d e : Entry A L) (b : Option L) : Entry A L :=
  ⟨d.dec ∪ e.dec,d.tests ∪ e.tests,b,
    d.finiteDec.union e.finiteDec,d.finiteTests.union e.finiteTests⟩

theorem combine_typed {k : O} {d e : Entry A L} (b : Option L)
    (hd : Typed F k d) (he : Typed F k e) : Typed F k (combine d e b) :=
  ⟨fun x a h => Or.elim h (hd.1 x a) (he.1 x a),
    fun y t l h => Or.elim h (hd.2 y t l) (he.2 y t l)⟩

theorem combine_checks {k : O} {d e : Entry A L} {b : Option L}
    {s : Set (Set A)} {w : W} (hb : F.allowed k w b)
    (hd : Checks F k s d w) (he : Checks F k s e w) :
    Checks F k s (combine d e b) w := by
  have h : (evalAt F k w (combine d e b)).tests =
      (evalAt F k w d).tests ∪ (evalAt F k w e).tests :=
    Set.image_union _ _ _
  refine ⟨hb,hd.2.chain,hd.2.finite_dec.union he.2.finite_dec,?_,?_,?_,?_,?_⟩
  · rw [h]; exact hd.2.finite_tests.union he.2.finite_tests
  · intro x a m
    exact Or.elim m (fun v => hd.2.anchored v) (fun v => he.2.anchored v)
  · intro x a m y hy hxy
    exact Or.elim m (fun v => hd.2.decor v hy hxy) (fun v => he.2.decor v hy hxy)
  · intro y t P m
    rw [h] at m
    exact Or.elim m (fun v => hd.2.tested v) (fun v => he.2.tested v)
  · intro y t P m x hx hxy ht
    rw [h] at m
    exact Or.elim m (fun v => hd.2.passes v hx hxy ht) (fun v => he.2.passes v hx hxy ht)

theorem admits_succ (hF : Persistent F) {i : O} {p q : Plan A L} (h : Through F i p q)
    {w : W} (hw : F.admits (Order.succ i) w p) : F.admits (Order.succ i) w q :=
  hF _ p q (fun k hk => h k (Order.lt_succ_iff.mp hk)) w hw

theorem join_last (hF : Persistent F) {i : O} {p q r : Plan A L}
    (hp : Good F (Order.succ i) p) (hq : Good F (Order.succ i) q)
    (same : F.nodes p.gens (Order.succ i) = F.nodes q.gens (Order.succ i))
    (hr : Good F i r) (hrp : Through F i r p) (hrq : Through F i r q)
    (b : Option L)
    (hb : ∀ w, F.admits (Order.succ i) w r → F.allowed (Order.succ i) w b ∧
      F.block (Order.succ i) w b ≤ F.block (Order.succ i) w (p.data (Order.succ i)).block ∧
      F.block (Order.succ i) w b ≤ F.block (Order.succ i) w (q.data (Order.succ i)).block) :
    Compatible F (Order.succ i) p q := by
  classical
  let j := Order.succ i
  let d := combine (p.data j) (q.data j) b
  let u : Plan A L := ⟨r.gens ∪ p.gens,fun k => if k = j then d else r.data k⟩
  have atTop : u.data j = d := ite_eq_left rfl
  have top : F.nodes u.gens j = F.nodes p.gens j := by
    unfold u
    rw [F.nodes_union,(above_empty F hr (Order.lt_succ i)).1,empty_union]
  have low (k) (hk : k ≤ i) :
      F.nodes u.gens k = F.nodes r.gens k ∧ u.data k = r.data k := by
    refine ⟨?_,ite_eq_right (hk.trans_lt (Order.lt_succ i)).ne⟩
    unfold u
    rw [F.nodes_union, Set.union_eq_self_of_subset_right (hrp k hk).1]
  have ur := through_eq F low
  have good : Good F j u := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro g hg
      exact (Finset.mem_union.mp hg).elim ((include_prefix F (Order.lt_succ i).le hr).gen g)
        (hp.gen g)
    · obtain ⟨s,hs,off⟩ := hr.data
      refine ⟨insert j s,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact ⟨le_rfl,i,rfl⟩
        · exact ⟨(hs k h).1.trans (Order.lt_succ i).le,(hs k h).2⟩
      · intro k hk
        simp only [Finset.mem_insert,not_or] at hk
        exact (ite_eq_right hk.1).trans (off k hk.2)
    · intro k hk
      rcases hk.eq_or_lt with rfl|h
      · rw [top]; exact hp.chain _ le_rfl
      · have hi := Order.lt_succ_iff.mp h
        rw [(low _ hi).1]; exact hr.chain _ hi
    · intro k
      by_cases h : k = j
      · rw [h,atTop]; exact combine_typed F b (hp.typed j) (hq.typed j)
      · simpa [u,h] using hr.typed k
    · intro k hk w hw
      rcases hk.eq_or_lt with e|h
      · subst k
        have wr := admits_succ F hF ur hw
        have hqw := hq.valid j le_rfl w (admits_succ F hF hrq wr)
        rw [top,atTop]
        apply combine_checks F (hb w wr).1 (hp.valid j le_rfl w (admits_succ F hF hrp wr))
        rw [same]
        exact hqw
      · have hi := Order.lt_succ_iff.mp h
        rw [(low _ hi).1,(low _ hi).2]
        exact hr.valid k hi w (persist F hF ur hi hw)
  refine ⟨u,good,?_,?_⟩
  · intro k hk
    rcases hk.eq_or_lt with e|h
    · subst k
      refine ⟨top.ge,?_,fun w hw => ?_⟩
      · rw [atTop]
        exact ⟨Set.subset_union_left,Set.subset_union_left⟩
      · change Moves F j (u.data j) (p.data j) w
        rw [atTop]; exact (hb w (admits_succ F hF ur hw)).2.1
    · exact through_trans F hF ur hrp k (Order.lt_succ_iff.mp h)
  · intro k hk
    rcases hk.eq_or_lt with e|h
    · subst k
      refine ⟨(top.trans same).ge,?_,fun w hw => ?_⟩
      · rw [atTop]
        exact ⟨Set.subset_union_right,Set.subset_union_right⟩
      · change Moves F j (u.data j) (q.data j) w
        rw [atTop]; exact (hb w (admits_succ F hF ur hw)).2.2
    · exact through_trans F hF ur hrq k (Order.lt_succ_iff.mp h)


theorem successor_cc (hF : Persistent F) {i : O}
    (reg : a.IsRegular) (ha : ℵ₀ < a) (low : Order.succ i < a.ord)
    {V : Type} (listH : V → A) (covers : F.H (Order.succ i) ⊆ range listH)
    (size : #V ^ ℵ₀ < a) (cc : BlockCC F i a) : CC F (Order.succ i) a := by
  classical
  intro I big p hp
  let j := Order.succ i
  choose c hc using fun x => code_gens F listH covers _ (hp x).gen
  let idx (x) := (c x,Ordinal.ToType.mk (o := j) ⟨i,Order.lt_succ i⟩)
  obtain ⟨t,ht,eq⟩ := thin reg big (few_codes ha low size) idx
  choose q hq hqp _ using fun x : t => restrict F hF (Order.lt_succ i).le (hp x.val)
  obtain ⟨x,y,ne,r,hr,hrx,hry,d,hd⟩ := cc t ht q hq (fun x => ((p x.val).data j).block)
    (fun x w hw => ((hp x.val).valid j le_rfl w (admits_succ F hF (hqp x) hw)).1)
  have same : (p x.val).gens = (p y.val).gens := by
    rw [← hc,← hc]
    exact congrArg (fun z => z.1.image (decodeGen j listH)) (eq x.val x.property y.val y.property)
  exact ⟨x.val,y.val,fun h => ne (Subtype.ext h),
    join_last F hF (hp x.val) (hp y.val) (by rw [same]) hr
      (through_trans F hF hrx (hqp x)) (through_trans F hF hry (hqp y)) d hd⟩

theorem zero_blank {p : Plan A L} (hp : Good F 0 p) :
    F.nodes p.gens 0 = ∅ ∧ p.data 0 = blank := by
  obtain ⟨s,hs,off⟩ := hp.data
  refine ⟨?_,off _ ?_⟩
  · apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_,_,ha,_⟩
    exact lt_irrefl _ ha.2.1
  · intro h
    obtain ⟨i,hi⟩ := (hs 0 h).2
    exact (lt_of_le_of_lt zero_le (Order.lt_succ i)).ne hi

theorem zero_cc (ha : ℵ₀ < a) : CC F 0 a := by
  intro I big p hp
  have n := one_lt_iff_nontrivial.mp ((one_lt_aleph0.trans ha).trans_le big)
  obtain ⟨i,j,hij⟩ := n
  refine ⟨i,j,hij,p i,hp _,through_self F _ _,through_eq F ?_⟩
  intro k hk
  have h : k = 0 := hk.antisymm zero_le
  rw [h]
  obtain ⟨n₁,d₁⟩ := zero_blank F (hp i)
  obtain ⟨n₂,d₂⟩ := zero_blank F (hp j)
  exact ⟨n₁.trans n₂.symm,d₁.trans d₂.symm⟩

/-- The cardinal bounds on the ground levels used at each step.
An enumeration of H_α is sufficient. -/
def SmallLevel (α : O) (a : Cardinal.{0}) : Prop :=
  a.IsRegular ∧ ℵ₀ < a ∧ α < a.ord ∧ ∃ (V : Type) (listH : V → A),
    F.H α ⊆ range listH ∧ #V ^ ℵ₀ < a

/-- Full chain-condition induction, conditional on the two-step
chain condition for the block over each earlier forcing. -/
theorem iterate_cc (hF : Persistent F) (hreg : θ.IsRegular) (hθ : ℵ₁ < θ)
    (hpow : ∀ ρ < θ, ρ ^ ℵ₀ < θ)
    (a : O → Cardinal.{0}) (inc : Monotone a)
    (small : ∀ α < θ.ord, a α < θ ∧ SmallLevel F α (a α))
    (blocks : ∀ i, Order.succ i < θ.ord → CC F i (a i) → BlockCC F i (a (Order.succ i))) :
    (∀ α < θ.ord, CC F α (a α)) ∧ CC F θ.ord θ := by
  have all (α : O) (hα : α < θ.ord) : CC F α (a α) := by
    induction α using Ordinal.limitRecOn with
    | zero => exact zero_cc F (small 0 hα).2.2.1
    | add_one i ih =>
      change Order.succ i < θ.ord at hα
      obtain ⟨_,reg,ha,low,V,listH,covers,size⟩ := small _ hα
      exact successor_cc F hF reg ha low listH covers size
        (blocks i hα (ih ((Order.lt_succ i).trans hα)))
    | limit α lim ih =>
      obtain ⟨_,reg,ha,low,V,listH,covers,size⟩ := small _ hα
      exact limit_cc F hF lim reg ha low listH covers size
        (fun β hb => ⟨a β,inc hb.le,ih β hb (hb.trans hα)⟩)
  exact ⟨all,theta_cc F hF hreg hθ hpow (fun β hb => ⟨a β,(small β hb).1.le,all β hb⟩)⟩

end Moore.Iteration
