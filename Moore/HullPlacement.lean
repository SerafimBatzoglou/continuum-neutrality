import Moore.HullGround

/-!
# The trace of a countable closed hull

Ordinal closure suffices at each successor. At an active limit the
computation of the initial segment of ω₁ is independent of the level.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set Cardinal Tag
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B}

structure Standard (G : Geometry F) (C : AntichainChoice U) (S : Set (Tag A L U)) : Prop where
  count : S.Countable
  closed : Closed (rules G C) S

namespace Standard
variable {G : Geometry F} {C : AntichainChoice U} {S : Set (Tag A L U)}
  (h : Standard G C S)
include h

theorem small : (objects S).Countable := objects_countable h.count

theorem zero : F.obj 0 ∈ objects S := h.closed [] (by simp) (by simp [rules])

theorem mu : F.obj μ.ord ∈ objects S := h.closed [] (by simp) (by simp [rules])

theorem knows_level {k : O} (hk : F.obj k ∈ objects S) : level k ∈ S :=
  h.closed [raw (F.obj k)] (by simp [show raw (F.obj k) ∈ S from hk])
    (Or.inl ⟨k,rfl,rfl⟩)

theorem knows_node {x : Set A} (hx : x.Countable) (mx : F.name x ∈ objects S) :
    node ⟨x,hx⟩ ∈ S :=
  h.closed [raw (F.name x)] (by simp [show raw (F.name x) ∈ S from mx])
    (Or.inr ⟨⟨x,hx⟩,rfl,rfl⟩)

theorem succ {k : O} (hk : F.obj k ∈ objects S) : F.obj (Order.succ k) ∈ objects S :=
  h.closed [level k] (by simp [h.knows_level hk]) (Or.inl (Or.inl (Or.inl rfl)))

theorem pred {k : O} (hk : F.obj (Order.succ k) ∈ objects S) : F.obj k ∈ objects S :=
  h.closed [level (Order.succ k)] (by simp only [List.mem_singleton]; rintro a rfl; exact h.knows_level hk)
    (Or.inl (Or.inl (Or.inr ⟨k,rfl,rfl⟩)))

theorem down {a k : O} (hk : F.obj k ∈ objects S) (le : a ≤ k) (lt : k < μ.ord) :
    F.obj a ∈ objects S := by
  obtain l|rfl := le.eq_or_lt.symm
  · exact h.closed [level k] (by simp [h.knows_level hk]) (Or.inl (Or.inr ⟨a,⟨l,lt⟩,rfl⟩))
  exact hk

theorem knows_cut {k : O} (hk : F.obj k ∈ objects S) (i : Fin 3) :
    F.obj (G.cut k i).ord ∈ objects S :=
  h.closed [level k] (by simp [h.knows_level hk]) (Or.inr ⟨i,rfl⟩)

theorem knows_height {x : Set A} (hx : x.Countable) (mx : F.name x ∈ objects S) :
    F.obj (F.height x) ∈ objects S :=
  h.closed [node ⟨x,hx⟩] (by simp [h.knows_node hx mx]) (Or.inr (Or.inr rfl))

theorem knows_bound {x : Set A} (hx : x.Countable) (mx : F.name x ∈ objects S)
    {k : O} (hk : F.obj k ∈ objects S) (i : Fin 3) :
    F.obj (F.bound k i (F.proj x k)) ∈ objects S :=
  h.closed [level k,node ⟨x,hx⟩] (by simp [h.knows_node hx mx,h.knows_level hk])
    (Or.inr ⟨i,rfl⟩)

theorem model : F.Model (objects S) where
  unfoldSmall := by
    intro x hx mx a ha
    exact h.closed [node ⟨x,hx⟩] (by simp [h.knows_node hx mx]) (Or.inl ⟨a,ha,rfl⟩)
  knowsCuts := by
    intro x hx mx
    exact h.closed [node ⟨x,hx⟩] (by simp [h.knows_node hx mx]) (Or.inr (Or.inl rfl))
  project := by
    intro x k hx mx hk
    exact h.closed [level k,node ⟨x,hx⟩] (by simp [h.knows_node hx mx,h.knows_level hk])
      (Or.inl rfl)
  height_lt := by
    intro x hx mx
    rw [G.height _ h.small]
    exact lt_rank.mpr ⟨F.height x,G.height_small hx,h.knows_height hx mx,le_rfl⟩
  bound_lt := by
    intro x k hx mx hk i
    have lt : F.bound k i (F.proj x k) < (G.cut k i).ord := by
      have cnt : (F.proj x k).Countable := hx.mono inter_subset_left
      rw [G.bound _ _ _ cnt]
      exact rank_lt _ (G.reg k i) (G.large k i) cnt
    rw [G.bound _ _ _ (show (F.proj (objects S) k).Countable from h.small.mono inter_subset_left)]
    exact lt_rank.mpr ⟨_,lt,⟨h.knows_bound hx mx hk i,G.ambient k i _ lt.le⟩,le_rfl⟩

theorem initial {a : O} (lt : a < μ.ord) :
    F.obj a ∈ objects S ↔ a < F.height (objects S) := by
  rw [G.height _ h.small,lt_rank]
  refine ⟨fun ma => ⟨a,lt,ma,le_rfl⟩,?_⟩
  rintro ⟨b,hb,mb,le⟩
  exact h.down mb le hb

theorem height_limit : Order.IsSuccLimit (F.height (objects S)) := by
  have lim := isSuccLimit_ord aleph0_lt_aleph_one.le
  have pos : 0 < F.height (objects S) := (h.initial lim.pos).mp h.zero
  refine ⟨fun m => pos.not_ge (m pos.le),Order.isSuccPrelimit_of_succ_lt ?_⟩
  intro a ha
  have lt := ha.trans (G.height_small h.small)
  exact (h.initial (lim.succ_lt lt)).mp (h.succ ((h.initial lt).mpr ha))

theorem intersection {k : O} {c : Cardinal.{0}} (uc : ℵ₀ < c)
    (mc : F.obj c.ord ∈ objects S) (mem : ∀ a ≤ c.ord, F.obj a ∈ F.H k) :
    AtCut F.toFrame c (F.proj (objects S) k) := by
  refine ⟨⟨mc,mem _ le_rfl⟩,⟨h.zero,mem _ zero_le⟩,fun a ha ma => ?_⟩
  have lt := (isSuccLimit_ord uc.le).succ_lt ha
  exact ⟨_,lt,⟨h.succ ma.1,mem _ lt.le⟩,Order.lt_succ a⟩

theorem node_at {k : O} (act : F.active (objects S) k) :
    Node F.toFrame G.cut k (F.proj (objects S) k) where
  small := h.small.mono inter_subset_left
  level := inter_subset_right
  active := (F.proj_active_iff _ le_rfl).mpr act
  limit := by
    unfold Frame.proj
    rw [F.height_restrict act.1]
    exact h.height_limit
  count := G.height_small (h.small.mono inter_subset_left)
  initial := by
    intro a ha
    unfold Frame.proj
    rw [F.height_restrict act.1]
    exact ⟨fun m => (h.initial ha).mp m.1,fun lt => ⟨(h.initial ha).mpr lt,G.ambient_mu k a ha.le⟩⟩
  atSucc := by
    rintro j rfl
    obtain ⟨b,mb,le,lt⟩ := act.2 j (Order.lt_succ j)
    have e := le.antisymm (Order.lt_succ_iff.mp lt)
    subst b
    exact ⟨h.intersection aleph0_lt_aleph_one h.mu (G.ambient_mu _),
      fun i => h.intersection (G.large _ i) (h.knows_cut (h.succ mb) i) (G.ambient _ i)⟩

theorem shape {k : O} (act : F.active (objects S) k) :
    F.shape k (F.proj (objects S) k) :=
  G.legal _ _ (h.node_at act)

end Standard

end
end Moore.Iteration.Skolem

