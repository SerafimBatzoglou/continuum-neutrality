import PaperII.HighSecondModels

/-! # Changing one board while keeping every other letter fixed -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

def agrees (b : Board X) (a : Atom X Mark) : Prop :=
  ∀ w ∈ b.data, w.1 = a.1 → w.2.1 = a.2.1 ∧ Mark.link w.2.2 a.2.2

def add (b : Board X) (a : Atom X Mark) (h : agrees b a) : Board X where
  data := insert a b.data
  valid := by
    intro x m y n e
    rcases Finset.mem_insert.mp m with rfl|m₀ <;> rcases Finset.mem_insert.mp n with rfl|n₀
    · exact ⟨rfl,Mark.refl _⟩
    · exact ⟨(h _ n₀ e.symm).1.symm,Mark.symm (h _ n₀ e.symm).2⟩
    · exact h _ m₀ e
    exact b.valid _ m₀ _ n₀ e

theorem added {b : Board X} {a : Atom X Mark} (h : agrees b a) {z} :
    z ∈ (add b a h).data ↔ z = a ∨ z ∈ b.data := Finset.mem_insert

namespace Program
variable {P : Program θ κ Y}

variable {T : Presentation P.F θ.ord}

theorem read_mono {p q : Cond _ T} (l : q ≤ p) : start q.plan ≤ start p.plan :=
  P.beginStep.down (through_shrink _ P.topModel.1 l)

theorem install {p : Cond _ T} {a : Prep (Site θ κ) Y} (h : a ≤ start p.plan) :
    ∃ q ≤ p, start q.plan = a := by
  obtain ⟨good,l⟩ := P.beginStep.install P.topModel.1 p.good h
  obtain ⟨q,e⟩ := T.cover good
  refine ⟨q,?_,?_⟩
  · change Through P.F _ q.plan p.plan
    rw [e]
    exact l
  rw [e]
  exact P.beginStep.at_put _ _

namespace Page
variable (A : P.Page i) (hi : i < θ.ord)

def active (i : O) (p : Cond _ T) := board (p.plan.data (Order.succ i)).block

include A hi
theorem valid (p : Cond _ T) :
    fits A.R A.b (p.plan.data (Order.succ i)).block p.plan :=
  A.decode (p.good.valid _ (Order.succ_le_of_lt hi) _ ((basis θ κ Y).sat_self _ _)).1

theorem active_mono {p q : Cond _ T} (l : q ≤ p) : active i q ≤ active i p :=
  (board_le A.pos _ _).mp (((basis θ κ Y).step P.M _ _ _).mp
    (l _ (Order.succ_le_of_lt hi))).2.2

theorem upgrade (p : Cond _ T) (x : Board (Site θ κ)) (l : x ≤ active i p)
    (ok : fits A.R A.b (pack x) p.plan) :
    ∃ q ≤ p, active i q = x := by
  let j := Order.succ i
  let r : Lot θ κ Y := ⟨p.plan.gens,fun k =>
    if k = j then {p.plan.data k with block := pack x} else p.plan.data k⟩
  have le : Through P.F θ.ord r p.plan := by
    intro k _
    apply ((basis θ κ Y).step P.M _ _ _).mpr
    refine ⟨Subset.rfl,?_,?_⟩
    · unfold r
      dsimp
      split <;> exact en_self _
    by_cases e : k = j
    · subst k
      apply (board_le A.pos _ _).mpr
      simp only [r,j,ite_eq_left,unpack]
      exact l
    simp [r,e]
  have good : Good P.F θ.ord r := by
    refine ⟨p.good.gen,?_,p.good.chain,?_,?_⟩
    · obtain ⟨s,hs,k⟩ := p.good.data
      refine ⟨insert j s,?_,?_⟩
      · intro m h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨Order.succ_le_of_lt hi,i,rfl⟩
        exact hs m h
      intro m h
      simp only [Finset.mem_insert,not_or] at h
      simp [r,h.1,k m h.2]
    · intro k
      unfold r
      dsimp
      split <;> exact p.good.typed _
    intro k hk w adm
    have old := p.good.valid k hk w (persist _ P.pers le hk adm)
    by_cases e : k = j
    · subst k
      have v := old.2
      have accept : (P.M j).accepts (pack x) p.plan := by
        rw [show j = Order.succ i from rfl,A.eq]
        exact ok
      simp only [r,ite_eq_left]
      exact ⟨Or.inr ⟨p.plan,persist _ P.pers le hk adm,accept⟩,
        v.chain,v.finite_dec,v.finite_tests,v.anchored,v.decor,v.tested,v.passes⟩
    simpa only [r,ite_eq_right e] using old
  obtain ⟨q,e⟩ := T.cover good
  refine ⟨q,?_,?_⟩
  · change Through P.F _ q.plan p.plan
    rw [e]
    exact le
  simp only [active,e,r,j,ite_eq_left,unpack]

theorem issue (p : Cond _ T) (a : Atom (Site θ κ) Mark) (h : agrees (active i p) a)
    (time : clock a.1 = i) (seen : Seen (start p.plan).tree a)
    (v : i = 1 ∨ vote A.R A.b p.plan a.1.2 a.2.1) :
    ∃ q ≤ p, active i q = add (active i p) a h := by
  apply A.upgrade hi
  · exact fun _ m => (added h).mpr (Or.inr m)
  intro z m
  rcases (added h).mp m with rfl|m
  · exact ⟨time,seen,v⟩
  exact A.valid hi p z m

end Page
end Program
end
end PaperII.HighSecond
