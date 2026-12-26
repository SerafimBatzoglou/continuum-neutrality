import Moore.Traces

/-!
# Conditions with prefix-dependent tests and block orders

The labels for tests and block entries stay in the ground presentation.
A world at level k interprets a prefix through all levels strictly below k.
We parameterize by these interpretations. The only assumption on their
interaction with the order is persistence of a prefix under strengthening.
In particular the test labels do not need to be absolute across prefixes.
-/
namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B]

structure Entry (A : Type u) (L : Type v) where
  dec : Set (Option (Set A) × A)
  tests : Set (Set A × O × L)
  block : Option L
  finiteDec : dec.Finite
  finiteTests : tests.Finite

def blank : Entry A L := ⟨∅,∅,none,Set.finite_empty,Set.finite_empty⟩

structure Plan (A : Type u) (L : Type v) where
  gens : Finset (Gen A)
  data : O → Entry A L

structure Language (A : Type u) (L : Type v) (W : Type w) (B : Type z)
    [PartialOrder B] [OrderTop B] extends Frame A where
  shape : O → Set A → Prop
  admits : O → W → Plan A L → Prop
  named : O → L → Prop
  read : O → W → L → Set A → Set A → Prop
  allowed : O → W → Option L → Prop
  block : O → W → Option L → B
  blankOk : ∀ k w, allowed k w none
  blankTop : ∀ k w, block k w none = ⊤

variable (F : Language A L W B)

def evalAt (k : O) (w : W) (d : Entry A L) : Payload A B :=
  ⟨d.dec, (fun t => (t.1,t.2.1,F.read k w t.2.2 t.1)) '' d.tests, F.block k w d.block⟩

def Checks (k : O) (s : Set (Set A)) (d : Entry A L) (w : W) : Prop :=
  F.allowed k w d.block ∧ F.Valid k s (evalAt F k w d)

def Enlarges (d e : Entry A L) : Prop := e.dec ⊆ d.dec ∧ e.tests ⊆ d.tests
def Moves (k : O) (d e : Entry A L) (w : W) : Prop :=
  F.block k w d.block ≤ F.block k w e.block

def Step (k : O) (p q : Plan A L) : Prop :=
  F.nodes q.gens k ⊆ F.nodes p.gens k ∧ Enlarges (p.data k) (q.data k) ∧
  ∀ w, F.admits k w p → Moves F k (p.data k) (q.data k) w

/-- The semantic persistence property. If the earlier levels of p
strengthen those of q, any world satisfying that prefix of p satisfies
the corresponding prefix of q. -/
def Persistent : Prop :=
  ∀ k p q, (∀ j < k, Step F j p q) → ∀ w, F.admits k w p → F.admits k w q

def Through (α : O) (p q : Plan A L) : Prop := ∀ k ≤ α, Step F k p q

def Supported (α : O) (d : O → Entry A L) : Prop :=
  ∃ s : Finset O, (∀ k ∈ s, k ≤ α ∧ ∃ i, k = Order.succ i) ∧ (∀ k, k ∉ s → d k = blank)

def Legal (α : O) (g : Gen A) : Prop :=
  g.body.Countable ∧ g.top ≤ α ∧ F.onTrace g g.top ∧ g.body ⊆ F.H g.top ∧
    ∀ k, F.onTrace g k → F.shape k (F.proj g.body k)

def Typed (k : O) (d : Entry A L) : Prop :=
  (∀ x a, (x,a) ∈ d.dec → a ∈ F.H k) ∧ (∀ y t l, (y,t,l) ∈ d.tests → F.named k l)

theorem typed_blank (k : O) : Typed F k blank := by simp [Typed, blank]

structure Good (α : O) (p : Plan A L) : Prop where
  gen : ∀ g ∈ p.gens, Legal F α g
  data : Supported α p.data
  chain : ∀ k ≤ α, F.Chain k (F.nodes p.gens k)
  typed : ∀ k, Typed F k (p.data k)
  valid : ∀ k ≤ α, ∀ w, F.admits k w p → Checks F k (F.nodes p.gens k) (p.data k) w

def Compatible (α : O) (p q : Plan A L) : Prop :=
  ∃ r, Good F α r ∧ Through F α r p ∧ Through F α r q

def Contains (M : Set A) (α : O) (p : Plan A L) : Prop :=
  ∀ k ≤ α, F.active M k → F.proj M k ∈ F.nodes p.gens k

theorem en_self (d : Entry A L) : Enlarges d d := ⟨Set.Subset.rfl,Set.Subset.rfl⟩
theorem en_blank (d : Entry A L) : Enlarges d blank := ⟨Set.empty_subset _,Set.empty_subset _⟩
theorem mv_self (d : Entry A L) (k : O) (w : W) : Moves F k d d w := le_rfl
theorem mv_blank (d : Entry A L) (k : O) (w : W) : Moves F k d blank w :=
  le_top.trans_eq (F.blankTop k w).symm

theorem check_blank {s : Set (Set A)} {k : O} (hc : F.Chain k s) (w : W) :
    Checks F k s blank w := by
  refine ⟨F.blankOk _ _,?_⟩
  have h : evalAt F k w blank = Payload.blank := by simp [evalAt,blank,Payload.blank,F.blankTop]
  rw [h]
  exact ⟨hc, Set.finite_empty, Set.finite_empty, by simp [Payload.blank],
    by simp [Payload.blank], by simp [Payload.blank], by simp [Payload.blank]⟩

theorem through_self (α : O) (p : Plan A L) : Through F α p p :=
  fun _ _ => ⟨Set.Subset.rfl,en_self _,fun _ _ => le_rfl⟩

theorem persist (hF : Persistent F) {α : O} {p q : Plan A L} (hp : Through F α p q)
    {k : O} (hk : k ≤ α) {w : W} (hw : F.admits k w p) : F.admits k w q :=
  hF k p q (fun j hj => hp j (hj.le.trans hk)) w hw

theorem through_trans (hF : Persistent F) {α : O} {p q r : Plan A L}
    (hp : Through F α p q) (hq : Through F α q r) : Through F α p r := by
  intro k hk
  obtain ⟨h₁,⟨h₂,h₃⟩,h₄⟩ := hp k hk
  obtain ⟨g₁,⟨g₂,g₃⟩,g₄⟩ := hq k hk
  exact ⟨g₁.trans h₁,⟨g₂.trans h₂,g₃.trans h₃⟩,
    fun w hw => le_trans (h₄ w hw) (g₄ w (persist F hF hp hk hw))⟩

theorem through_shrink {β α : O} (hb : β ≤ α) {p q : Plan A L}
    (hp : Through F α p q) : Through F β p q :=
  fun k hk => hp k (hk.trans hb)

theorem through_eq {β : O} {p q : Plan A L}
    (h : ∀ k ≤ β, F.nodes p.gens k = F.nodes q.gens k ∧ p.data k = q.data k) :
    Through F β p q := by
  intro k hk
  obtain ⟨hn,hd⟩ := h k hk
  exact ⟨hn.ge,hd ▸ en_self _,fun _ _ => by rw [hd]; exact mv_self _ _ _ _⟩

theorem contains_mono {α : O} {p q : Plan A L} {M : Set A}
    (hp : Through F α p q) (hq : Contains F M α q) : Contains F M α p :=
  fun k hk ha => (hp k hk).1 (hq k hk ha)

/-- A trace below a cut is empty or has a last level. -/
theorem last_level (g : Gen A) (β : O)
    (hn : ∃ j ≤ β, F.onTrace g j) :
    ∃ h ≤ β, F.onTrace g h ∧ ∀ k ≤ β, F.onTrace g k → k ≤ h := by
  let S := {h | h ≤ β ∧ ∀ k ≤ β, F.onTrace g k → k ≤ h}
  have ne : S.Nonempty := ⟨β, le_rfl, fun _ hk _ => hk⟩
  let h := wellFounded_lt.min S ne
  have hs : h ∈ S := wellFounded_lt.min_mem S ne
  obtain ⟨j,hj,hgj⟩ := hn
  refine ⟨h,hs.1, F.closed_trace (hgj.2.1.trans_le (hs.2 j hj hgj)) ?_,hs.2⟩
  intro b hb
  by_contra! H
  have hbS : b ∈ S := by
    refine ⟨hb.le.trans hs.1, fun k hk hkg => ?_⟩
    by_contra! hbk
    exact (H k hkg hbk).not_ge (hs.2 k hk hkg)
  exact hb.not_ge (WellFoundedLT.min_le hbS)

theorem legal_trim {g : Gen A} {β h : O} (hcnt : g.body.Countable)
    (hshape : ∀ k, F.onTrace g k → F.shape k (F.proj g.body k))
    (hh : h ≤ β) (ha : F.onTrace g h) : Legal F β (F.trim g h) := by
  refine ⟨hcnt.mono Set.inter_subset_left,hh,(F.trim_onTrace ha h).mpr ⟨le_rfl,ha⟩,
    Set.inter_subset_right,?_⟩
  intro k hk
  obtain ⟨hkh,hkg⟩ := (F.trim_onTrace ha k).mp hk
  change F.shape k (F.proj (F.proj g.body h) k)
  rw [F.proj_proj g.body hkh]
  exact hshape k hkg

/-- Every restriction is again presented by finitely many generators.
The input need not itself end at an active level. -/
theorem cut_family (q : Finset (Gen A)) (β : O)
    (hq : ∀ g ∈ q, g.body.Countable ∧ ∀ k, F.onTrace g k → F.shape k (F.proj g.body k)) :
    ∃ p : Finset (Gen A), (∀ g ∈ p, Legal F β g) ∧
      ∀ k ≤ β, F.nodes p k = F.nodes q k := by
  classical
  induction q using Finset.induction_on with
  | empty => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | @insert g q hn ih =>
    obtain ⟨p,hp,hpq⟩ := ih (fun t ht => hq t (Finset.mem_insert_of_mem ht))
    obtain ⟨hcnt,hsh⟩ := hq g (Finset.mem_insert_self ..)
    by_cases h : ∃ j ≤ β, F.onTrace g j
    · obtain ⟨j,hj,haj,maxj⟩ := last_level F g β h
      refine ⟨insert (F.trim g j) p, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact legal_trim F hcnt hsh hj haj
        · exact hp t ht
      intro k hk
      ext x
      constructor
      · rintro ⟨a,ha,hak,rfl⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · obtain ⟨hkj,hgk⟩ := (F.trim_onTrace haj k).mp hak
          exact ⟨g,Finset.mem_insert_self ..,hgk,(F.proj_proj g.body hkj).symm⟩
        · have hx : F.proj a.body k ∈ F.nodes q k := (hpq _ hk) ▸ ⟨a,ha,hak,rfl⟩
          obtain ⟨b,hb,hbk,he⟩ := hx
          exact ⟨b,Finset.mem_insert_of_mem hb,hbk,he⟩
      · rintro ⟨a,ha,hak,rfl⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · have hkj := maxj k hk hak
          exact ⟨F.trim _ _,Finset.mem_insert_self ..,
            (F.trim_onTrace haj k).mpr ⟨hkj,hak⟩,F.proj_proj _ hkj⟩
        · have hx : F.proj a.body k ∈ F.nodes p k := (hpq _ hk).symm ▸ ⟨a,ha,hak,rfl⟩
          obtain ⟨b,hb,hbk,he⟩ := hx
          exact ⟨b,Finset.mem_insert_of_mem hb,hbk,he⟩
    · refine ⟨p,hp,?_⟩
      intro k hk
      rw [hpq k hk]
      ext x
      constructor
      · rintro ⟨a,ha,ha'⟩
        exact ⟨a,Finset.mem_insert_of_mem ha,ha'⟩
      · rintro ⟨a,ha,hak,he⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact False.elim (h ⟨k,hk,hak⟩)
        · exact ⟨a,ha,hak,he⟩

theorem restrict (hF : Persistent F) {α β : O} (hb : β ≤ α)
    {p : Plan A L} (hp : Good F α p) :
    ∃ q, Good F β q ∧ Through F β q p ∧ Through F β p q := by
  classical
  obtain ⟨gs,hgs,hn⟩ := cut_family F p.gens β (by
    intro g hg
    exact ⟨(hp.gen g hg).1,(hp.gen g hg).2.2.2.2⟩)
  let q : Plan A L := ⟨gs,fun k => if k ≤ β then p.data k else blank⟩
  have hd (k) (hk : k ≤ β) : q.data k = p.data k := ite_eq_left hk
  have hqp : Through F β q p := through_eq F (fun k hk => ⟨hn k hk,hd k hk⟩)
  refine ⟨q,⟨hgs,?_,?_,?_,?_⟩,hqp,
    through_eq F (fun k hk => ⟨(hn k hk).symm,(hd k hk).symm⟩)⟩
  · obtain ⟨s,hs,hs'⟩ := hp.data
    refine ⟨s.filter (· ≤ β),?_,?_⟩
    · intro k hk
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
      exact ⟨h₂,(hs k h₁).2⟩
    · intro k hk
      by_cases h : k ≤ β
      · exact (hd k h).trans (hs' k (fun h' => hk (Finset.mem_filter.mpr ⟨h',h⟩)))
      · exact ite_eq_right h
  · intro k hk
    change F.Chain k (F.nodes gs k)
    rw [hn k hk]
    exact hp.chain k (hk.trans hb)
  · intro k
    by_cases h : k ≤ β
    · rw [hd k h]; exact hp.typed k
    · simpa [q,h] using typed_blank F k
  · intro k hk w hw
    rw [hd k hk]
    change Checks F k (F.nodes gs k) (p.data k) w
    rw [hn k hk]
    exact hp.valid k (hk.trans hb) w (persist F hF hqp hk hw)


/-- Sufficient checks for pasting one level, independent of earlier
coordinates. A single label is chosen before quantifying over worlds. -/
structure Joint (k : O) (q r : Plan A L) (d : Entry A L) : Prop where
  choice : d = q.data k ∨ d = r.data k
  grow : Enlarges d (q.data k) ∧ Enlarges d (r.data k)
  chain : F.Chain k (F.nodes q.gens k ∪ F.nodes r.gens k)
  checks : ∀ w, Checks F k (F.nodes q.gens k) (q.data k) w →
    Checks F k (F.nodes r.gens k) (r.data k) w →
    Checks F k (F.nodes q.gens k ∪ F.nodes r.gens k) d w ∧
      Moves F k d (q.data k) w ∧ Moves F k d (r.data k) w

theorem joint_symm {k : O} {q r : Plan A L} {d : Entry A L}
    (h : Joint F k q r d) : Joint F k r q d := by
  refine ⟨h.choice.symm,h.grow.symm,?_,?_⟩
  · rw [Set.union_comm]; exact h.chain
  · intro w hr hq
    rw [Set.union_comm]
    exact ⟨(h.checks w hq hr).1,(h.checks w hq hr).2.symm⟩

theorem joint_left {k : O} {q r : Plan A L}
    (hq : F.Chain k (F.nodes q.gens k)) (hr : F.nodes r.gens k ⊆ F.nodes q.gens k)
    (hd : r.data k = blank) : Joint F k q r (q.data k) := by
  refine ⟨Or.inl rfl,⟨en_self _,by rw [hd]; exact en_blank _⟩,?_,?_⟩
  · rw [Set.union_eq_self_of_subset_right hr]; exact hq
  · intro w h _
    rw [Set.union_eq_self_of_subset_right hr, hd]
    exact ⟨h,mv_self _ _ _ _,mv_blank _ _ _ _⟩

/-- If the prefix has a common strengthening and every later level
can use the union of the two node families, one obtains a full common
strengthening. The proof of validity and extension proceeds by simultaneous
induction over the levels, so that it applies to prefix-dependent checks. -/
theorem paste (hF : Persistent F) {α β : O} (hb : β ≤ α) {q r p : Plan A L}
    (hq : Good F α q) (hr : Good F α r) (hp : Good F β p)
    (hpq : Through F β p q) (hpr : Through F β p r)
    (tail : ∀ k, β < k → k ≤ α → ∃ d, Joint F k q r d) :
    ∃ u, Good F α u ∧ Through F α u q ∧ Through F α u r ∧ Through F β u p := by
  classical
  have pick (k : O) : ∃ d, (d = p.data k ∨ d = q.data k ∨ d = r.data k) ∧
      (k ≤ β → d = p.data k) ∧ (β < k → k ≤ α → Joint F k q r d) := by
    by_cases hl : k ≤ β
    · exact ⟨p.data k,Or.inl rfl,fun _ => rfl,fun hk => False.elim (hk.not_ge hl)⟩
    by_cases ha : k ≤ α
    · obtain ⟨d,hd⟩ := tail k (lt_of_not_ge hl) ha
      exact ⟨d,Or.inr hd.choice,fun h => False.elim (hl h),fun _ _ => hd⟩
    exact ⟨p.data k,Or.inl rfl,fun _ => rfl,fun _ h => False.elim (ha h)⟩
  choose data hd using pick
  let u : Plan A L := ⟨p.gens ∪ (q.gens ∪ r.gens), data⟩
  have low (k) (hk : k ≤ β) :
      F.nodes u.gens k = F.nodes p.gens k ∧ u.data k = p.data k := by
    refine ⟨?_, (hd k).2.1 hk⟩
    unfold u
    rw [F.nodes_union, F.nodes_union]
    exact Set.union_eq_self_of_subset_right (Set.union_subset (hpq k hk).1 (hpr k hk).1)
  have high (k) (hk : β < k) :
      F.nodes u.gens k = F.nodes q.gens k ∪ F.nodes r.gens k := by
    have hem : F.nodes p.gens k = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨g,hg,ha,_⟩
      exact hk.not_ge (ha.1.trans (hp.gen g hg).2.1)
    unfold u
    rw [F.nodes_union, F.nodes_union, hem, Set.empty_union]
  have hup := through_eq F low
  have levels (k) (hk : k ≤ α) :
      Step F k u q ∧ Step F k u r ∧ F.Chain k (F.nodes u.gens k) ∧
        ∀ w, F.admits k w u → Checks F k (F.nodes u.gens k) (u.data k) w := by
    induction k using (wellFounded_lt : WellFounded ((· < ·) : O → O → Prop)).induction with
    | h k ih =>
      rcases le_or_gt k β with h|h
      · refine ⟨through_trans F hF hup hpq _ h,through_trans F hF hup hpr _ h,?_⟩
        rw [(low k h).1,(low k h).2]
        exact ⟨hp.chain _ h,fun w hw => hp.valid _ h w (persist F hF hup h hw)⟩
      have hj : Joint F k q r (u.data k) := (hd k).2.2 h hk
      have check (w) (hw : F.admits k w u) :=
        hj.checks w
          (hq.valid k hk w (hF k u q (fun j hj => (ih j hj (hj.le.trans hk)).1) w hw))
          (hr.valid k hk w (hF k u r (fun j hj => (ih j hj (hj.le.trans hk)).2.1) w hw))
      refine ⟨⟨?_,hj.grow.1,fun w hw => (check w hw).2.1⟩,
          ⟨?_,hj.grow.2,fun w hw => (check w hw).2.2⟩,?_⟩
      · rw [high k h]; exact Set.subset_union_left
      · rw [high k h]; exact Set.subset_union_right
      · rw [high k h]; exact ⟨hj.chain,fun w hw => (check w hw).1⟩
  refine ⟨u,⟨?_,?_,fun k h => (levels k h).2.2.1,?_,fun k h => (levels k h).2.2.2⟩,
    fun k h => (levels k h).1,fun k h => (levels k h).2.1,hup⟩
  · intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨h₁,h₂,h₃⟩ := hp.gen g hg
      exact ⟨h₁,h₂.trans hb,h₃⟩
    · exact (Finset.mem_union.mp hg).elim (hq.gen g) (hr.gen g)
  · obtain ⟨sp,hp1,hp2⟩ := hp.data
    obtain ⟨sq,hq1,hq2⟩ := hq.data
    obtain ⟨sr,hr1,hr2⟩ := hr.data
    refine ⟨sp ∪ (sq ∪ sr),?_,?_⟩
    · intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact ⟨(hp1 k hk).1.trans hb,(hp1 k hk).2⟩
      · exact (Finset.mem_union.mp hk).elim (hq1 k) (hr1 k)
    · intro k hk
      simp only [Finset.mem_union, not_or] at hk
      rcases (hd k).1 with h | h | h
      · exact h.trans (hp2 k hk.1)
      · exact h.trans (hq2 k hk.2.1)
      · exact h.trans (hr2 k hk.2.2)
  · intro k
    change Typed F k (data k)
    rcases (hd k).1 with h|h|h
    · rw [h]; exact hp.typed k
    · rw [h]; exact hq.typed k
    · rw [h]; exact hr.typed k

theorem reduction (hF : Persistent F) {α β : O} (hb : β ≤ α) {q p : Plan A L}
    (hq : Good F α q) (hp : Good F β p) (hpq : Through F β p q) :
    ∃ u, Good F α u ∧ Through F α u q ∧ Through F β u p := by
  obtain ⟨u,hu,huq,_,hup⟩ := paste F hF hb hq hq hp hpq hpq (by
    intro k _ hk
    refine ⟨q.data k,Or.inl rfl,⟨en_self _,en_self _⟩,?_,?_⟩
    · rw [Set.union_self]; exact hq.chain _ hk
    · intro w h _
      rw [Set.union_self]
      exact ⟨h,mv_self _ _ _ _,mv_self _ _ _ _⟩)
  exact ⟨u,hu,huq,hup⟩

end Moore.Iteration


