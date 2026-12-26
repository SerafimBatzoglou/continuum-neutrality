import PaperII.PositionTransfer

/-! # Boolean indexing by actual initial ordinals -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

open Preparation
variable {β ξ : O} {F : O → K}

/-- The least infinite cardinal survives every forcing. -/
theorem countable_preserved : Preserved P ℵ₀ := by
  intro α l p f t u v
  have small : #α.ToType < ℵ₀ := (mk_toType _).trans_lt (lt_ord.mp l)
  let _ := mk_lt_aleph0_iff.mp small
  let _ := Fintype.ofFinite α.ToType
  have finite (s : Finset α.ToType) : ∃ q ≤ p, ∀ i ∈ s, ∃ y, (f i y).atCond q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,by simp⟩
    | insert i s _ ih =>
      obtain ⟨q,e,b⟩ := ih
      obtain ⟨r,d,y,h⟩ := (some_at ..).mp (t i) q e
      refine ⟨r,d.trans e,?_⟩
      intro j w
      rcases Finset.mem_insert.mp w with rfl|k
      · exact ⟨y,h⟩
      obtain ⟨z,hz⟩ := b j k
      exact ⟨z,Value.down _ d hz⟩
  obtain ⟨q,d,k⟩ := finite Finset.univ
  choose g h using fun i => k i (Finset.mem_univ _)
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨r,l,i,b⟩ := (some_at ..).mp (v y) q d
    exact ⟨i,u r (l.trans d) i _ _ (Value.down _ l (h i)) b⟩
  exact small.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_surjective onto))

/-- The test for an arbitrary ordinal to be initial below a condition,
using total surjections on all refinements. -/
def InitialOrdinal (p : P) (ξ : O) : Prop :=
  ∀ α < ξ, ∀ q ≤ p, ∀ f : α.ToType → ξ.ToType → Value P,
    (∀ i, (⨆ y, f i y).atCond q) →
    (∀ r ≤ q, ∀ i y z, (f i y).atCond r → (f i z).atCond r → y = z) →
    ¬ ∀ y, (⨆ i, f i y).atCond q

theorem InitialOrdinal.old (s : InitialOrdinal p ξ) : ξ.card.ord = ξ := by
  refine (ord_card_le _).eq_of_not_lt ?_
  intro lt
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType ξ.card).trans (mk_toType ξ).symm)
  exact s _ lt p le_rfl (fun i y => Value.const _ (e i = y))
    (fun i => BooleanTest.Game.pick_at (e i) rfl)
    (fun _ _ _ _ _ a b => Eq.trans (Eq.symm a) b)
    (fun y => BooleanTest.Game.pick_at (e.symm y) (e.apply_symm_apply y))

theorem initial_ord_iff : InitialOrdinal p κ.ord ↔ InitialAt p κ := by
  constructor
  · rintro s μ l q d ⟨G⟩
    have a : Nonempty (Index κ) :=
      ⟨Ordinal.ToType.mk ⟨0,lt_ord.mpr (by rw [Ordinal.card_zero]; exact bot_le.trans_lt l)⟩⟩
    obtain ⟨f,t,u,v⟩ := G.totalize (Classical.choice a)
    exact s _ (ord_lt_ord.mpr l) q d f t u v
  intro s α l q d f _ u v
  have e : Covers q (Index α.card) α.ToType := cover (by rw [mk_ord_toType,mk_toType])
  exact s α.card (lt_ord.mp l) q d (e.trans ⟨⟨f,u,v⟩⟩)

theorem initial_iff : InitialOrdinal p ξ ↔ ξ.card.ord = ξ ∧ InitialAt p ξ.card := by
  constructor
  · exact fun h => ⟨h.old,initial_ord_iff.mp (by rw [h.old]; exact h)⟩
  rintro ⟨a,b⟩
  exact a ▸ initial_ord_iff.mpr b

theorem initial_everywhere : (∀ p : P, InitialOrdinal p ξ) ↔ Neutral.Target.Initial P ξ :=
  ⟨fun h α l p => h p α l p le_rfl,fun h _ α l q _ => h α l q⟩

/-- At each position take the initial ordinal of the corresponding
representative. The ordinal may be decided differently on disjoint cones. -/
def entry (F : O → K) (i ξ : O) : Value P :=
  close fun p => InitialOrdinal p ξ ∧ EqualSize p ξ.card (F i)

theorem entry_of {i : O} (s : InitialOrdinal p ξ) (e : EqualSize p ξ.card (F i)) :
    (entry F i ξ).atCond p :=
  fun q l => ⟨q,le_rfl,fun α h r d => s α h r (d.trans l),e.down l⟩

theorem entry_initial {i : O} (h : (entry F i ξ).atCond p) : InitialOrdinal p ξ := by
  intro α l q d f t u v
  obtain ⟨r,k,b,_⟩ := h q d
  exact b α l r le_rfl f (fun i => Value.down _ k (t i))
    (fun s e => u s (e.trans k)) (fun y => Value.down _ k (v y))

theorem entry_unique {i ν : O} (h : (entry F i ξ).atCond p)
    (k : (entry F i ν).atCond p) : ξ = ν := by
  obtain ⟨q,l,a,b⟩ := h p le_rfl
  obtain ⟨r,d,c,e⟩ := k q l
  have eq := ((b.down d).trans e.symm).eq ((initial_iff.mp a).2.down d) (initial_iff.mp c).2
  exact a.old.symm.trans ((congrArg Cardinal.ord eq).trans c.old)

theorem entry_total (i : O) (p : P) : ∃ q ≤ p, ∃ ξ, (entry F i ξ).atCond q := by
  obtain ⟨q,d,μ,_,s,e⟩ := chooseInitial p (F i)
  exact ⟨q,d,μ.ord,entry_of (initial_ord_iff.mpr s) (by rw [card_ord]; exact e)⟩

theorem Interval.increase (s : Interval P θ κ β F) {i j ν : O} (l : i < j) (e : j ≤ β)
    (h : (entry F i ξ).atCond p) (k : (entry F j ν).atCond p) : ξ < ν := by
  obtain ⟨q,d,a,b⟩ := h p le_rfl
  obtain ⟨r,m,c,f⟩ := k q d
  have gt : ξ.card < ν.card := lt_of_not_ge fun l' => s.strict i j l e r
    (((b.2.down m).trans (old l')).trans f.1)
  exact a.old.symm.trans_lt ((ord_lt_ord.mpr gt).trans_eq c.old)

/-- Exact Boolean-valued enumeration of all initial ordinals in the
specified interval, indexed by the ordinals up to and including β. -/
structure Enumeration (P : Type) [Preorder P] (θ κ : K) (β : O)
    (v : O → O → Value P) : Prop where
  first : ∀ p : P, (v 0 θ.ord).atCond p
  last : ∀ p : P, (v β κ.ord).atCond p
  total : ∀ i ≤ β, ∀ p : P, ∃ q ≤ p, ∃ ξ, (v i ξ).atCond q
  unique : ∀ p i ξ ν, i ≤ β → (v i ξ).atCond p → (v i ν).atCond p → ξ = ν
  increasing : ∀ p i j ξ ν, i < j → j ≤ β → (v i ξ).atCond p → (v j ν).atCond p → ξ < ν
  initial : ∀ p i ξ, i ≤ β → (v i ξ).atCond p → InitialOrdinal p ξ
  exhaustive : ∀ ξ, θ.ord ≤ ξ → ξ ≤ κ.ord → ∀ p : P,
      InitialOrdinal p ξ → ∃ q ≤ p, ∃ i ≤ β, (v i ξ).atCond q

theorem Interval.enumerate (s : Interval P θ κ β F) (a : Preserved P θ) (b : Preserved P κ) :
    Enumeration P θ κ β (entry F) := by
  refine ⟨?_,?_,fun i _ p => entry_total i p,
    fun _ _ _ _ _ => entry_unique,fun _ _ _ _ _ => s.increase,fun _ _ _ _ => entry_initial,?_⟩
  · intro p
    apply entry_of (initial_ord_iff.mpr (preserved a p))
    rw [card_ord,s.start]
    exact ⟨old le_rfl,old le_rfl⟩
  · intro p
    apply entry_of (initial_ord_iff.mpr (preserved b p))
    rw [card_ord]
    exact s.endPoint p
  intro ξ l u p h
  have lo := ord_le_ord.mp (l.trans_eq h.old.symm)
  have hi := ord_le_ord.mp (h.old.le.trans u)
  obtain ⟨q,d,i,k,g⟩ := s.complete _ lo hi p
  exact ⟨q,d,i,k,entry_of (fun α e r m => h α e r (m.trans d)) g⟩

theorem Enumeration.bounds {v : O → O → Value P} (s : Enumeration P θ κ β v)
    {i : O} (l : i ≤ β) (h : (v i ξ).atCond p) : θ.ord ≤ ξ ∧ ξ ≤ κ.ord := by
  constructor
  · rcases (show (0 : O) ≤ i from bot_le).eq_or_lt with rfl|lt
    · exact (s.unique p _ _ _ l (s.first p) h).le
    exact (s.increasing p _ _ _ _ lt l (s.first p) h).le
  rcases l.eq_or_lt with rfl|lt
  · exact (s.unique p _ _ _ le_rfl h (s.last p)).le
  exact (s.increasing p _ _ _ _ lt le_rfl h (s.last p)).le


end PaperII.Position
end
