import Neutral.Frame
/-! PFA produces a directed family visiting all countable ordinals and
the three constants. Only the union of its nodes needs to be collapsed. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {K : Cuts a b c} {R : Request}

structure Stack (R : Request) (K : Cuts a b c) where
  F : I → Set c.ToType
  shape : ∀ i, Shape (F i)
  strict : ∀ i j, i < j → Ahead a b (F i) (F j)
  cont : ∀ δ, Limit δ → ∀ x ∈ F δ, ∃ i < δ, x ∈ F i
  tail : ∀ δ, Limit δ → R.Tail K F δ

namespace Stack
variable (S : Stack R K)
def carrier := ⋃ i, S.F i

theorem small : #S.carrier ≤ ℵ₁ := by
  apply (mk_iUnion_le S.F).trans
  rw [Branches.level_card]
  refine le_trans (mul_le_mul' le_rfl ?_) (mul_eq_self aleph0_lt_aleph_one.le).le
  have : Nonempty I := ⟨Syntax.firstLimit⟩
  exact ciSup_le fun i => (mk_le_aleph0_iff.mpr (S.shape i).small.to_subtype).trans
    aleph0_lt_aleph_one.le

theorem mono : Monotone S.F := by
  intro i j l
  obtain rfl|g := eq_or_lt_of_le l
  · exact le_rfl
  · exact (S.strict i j g).sub

theorem build {G : Set (Condition R K)} (d : DirectedOn (· ≥ ·) G)
    (mu : ∀ i, ∃ p ∈ G, up K.mu.le i ∈ p.last) :
    ∃ S : Stack R K, ∀ p ∈ G, p.last ⊆ S.carrier := by
  obtain ⟨F,e⟩ := Condition.join d
  have high (i : I) : ∃ p ∈ G, i ≤ p.top := by
    by_contra! h
    let Z := {j : I | ∃ p ∈ G, p.top = j}
    have s : Z.Countable := (Branches.initial_countable i).mono (by
      rintro _ ⟨p,m,rfl⟩
      exact h p m)
    have u : (⋃ j ∈ Z, F j).Countable := s.biUnion (by
      rintro _ ⟨p,m,rfl⟩
      rw [e p m _ le_rfl]
      exact (p.shape _ le_rfl).small)
    have v : (univ : Set I).Countable := (u.preimage (up_mono K.mu.le).injective).mono (by
      intro j _
      obtain ⟨p,m,l⟩ := mu j
      exact mem_iUnion₂.mpr ⟨p.top,⟨p,m,rfl⟩,by rwa [e p m _ le_rfl]⟩)
    exact aleph0_lt_aleph_one.not_ge (Branches.level_card ▸
      (show #I ≤ ℵ₀ from mk_le_aleph0_iff.mpr (countable_univ_iff.mp v)))
  have last (δ) (l : Limit δ) : (∀ x ∈ F δ, ∃ i < δ, x ∈ F i) ∧ R.Tail K F δ := by
    obtain ⟨p,m,h⟩ := high δ
    exact p.merge h (fun i t => e p m _ (t.trans h)) l
  refine ⟨⟨F,?_,?_,fun δ l => (last δ l).1,fun δ l => (last δ l).2⟩,?_⟩
  · intro i
    obtain ⟨p,m,h⟩ := high i
    rw [e p m _ h]
    exact p.shape _ h
  · intro i j l
    obtain ⟨p,m,h⟩ := high j
    rw [e p m _ (l.le.trans h),e p m _ h]
    exact p.strict _ h _ l
  · intro p m x h
    exact mem_iUnion.mpr ⟨p.top,show x ∈ F p.top by rwa [e p m _ le_rfl]⟩

theorem from_pfa (R : Request) (K : Cuts a b c) (h : PhiTree.PFA) {B : Set c.ToType}
    (s : B.Countable) : ∃ S : Stack R K, B ⊆ S.carrier ∧ ∀ i, up K.mu.le i ∈ S.carrier := by
  obtain ⟨p⟩ := Condition.inhabited R K
  let D (i : I) : Set (Condition R K) := {q | insert (up K.mu.le i) B ⊆ q.last}
  have den (i) (r : Condition R K) (_ : r ≤ p) : ∃ q ≤ r, q ∈ D i := by
    obtain ⟨q,l,t,m⟩ := r.append (s.insert (up K.mu.le i))
    exact ⟨q,l,m _ le_rfl t⟩
  obtain ⟨G,_,d,_,hit⟩ := h _ (Frame.proper R K) p I Branches.level_card.le D den
  have cover (i : I) : ∃ q ∈ G, up K.mu.le i ∈ q.last := by
    obtain ⟨q,m,u⟩ := hit i
    exact ⟨q,m,u (mem_insert _ _)⟩
  obtain ⟨S,u⟩ := build d cover
  obtain ⟨q,m,t⟩ := hit Syntax.firstLimit
  refine ⟨S,((subset_insert _ _).trans t).trans (u q m),?_⟩
  intro i
  obtain ⟨r,e,v⟩ := cover i
  exact u r e v
end Stack
end
end Neutral.Compact
