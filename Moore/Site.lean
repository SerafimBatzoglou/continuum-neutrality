import Moore.Platform
import Moore.TableEval

/-!
Node and ladder fields of the quotient presentation. The table
family used here need not exhaust all names in a later universe.
-/
namespace Moore.Coding.Data
open Iteration Traces Ordinal Cardinal Set Reading
open Continuum (Index)
noncomputable section
universe u
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}
  {M : Data A T θ τ} {i : O} {D : Record τ A}
  {R : Presentation (M.base.language D) i}

structure Catalogue (R : Presentation (M.base.language D) i) where
  entries : Index τ → Table (Cond _ R)
  named : (D (Order.succ i)).named =
    Sum.elim (fun j => Ladder (entries j)) (fun _ => False)
  test : (D (Order.succ i)).test =
    Sum.elim (fun j y x p => M.trial i (marks M.base R (entries j) p) y x)
      (fun _ _ _ _ => False)

def catalogue {U : Presentation M.order θ.ord} (z : Bounds.PlanData M U) (j : Index θ) :
    Catalogue (z.earlier j) where
  entries := (z.book j).catalog
  named := congrArg Signals.named (z.eq j)
  test := congrArg Signals.test (z.eq j)

def activeSet (R : Presentation (M.base.language D) i) (G : Set (Cond _ R)) :=
  {x | Available (M.base.language D) i (imageOf M.base R G) x}

theorem active_subset (G : Set (Cond _ R)) {x} (mem : x ∈ activeSet R G) :
    x ∈ Lists.smallParts (M.frame.H (Order.succ i)) :=
  ⟨mem.1.1,mem.1.2.2.2.1⟩

theorem exists_platform (G : Set (Cond _ R)) (level : Lists τ (M.frame.H (Order.succ i)))
    (le : ℵ₀ ≤ τ) (pow : τ ^ ℵ₀ ≤ τ)
    (a : Facts M i (activeSet R G))
    (st : ∀ j : (M.cuts i).c.ToType, M.frame.obj j.toOrd.val ∈ M.frame.H (Order.succ i)) :
    Nonempty (Platform M i (activeSet R G)) := by
  obtain ⟨Z⟩ := reindex level
  obtain ⟨X⟩ := reindex ((level.countable_sets le pow).smaller
    (show activeSet R G ⊆ _ from fun _ h => active_subset G h))
  exact ⟨Z,X,a,st⟩

namespace Catalogue
variable (C : Catalogue R) {G : Set (Cond _ R)}

abbrev J := {k // Ladder (C.entries k)}

structure Evaluation (G : Set (Cond _ R)) where
  label : C.J → LadderTable
  good : ∀ j, GoodLadder (label j)
  agrees : ∀ j, Log.TableMatches G (label j) (decisions (C.entries j.val))

theorem evaluation (dir : DirectedOn (· ≥ ·) G)
    (meet : ∀ j : C.J, Label.Hits G (C.entries j.val)) :
    Nonempty (C.Evaluation G) := by
  choose e he eq using fun j : C.J => (meet j).table j.property dir
  exact ⟨e,he,eq⟩

def site (P : Platform M i (activeSet R G)) (empty : M.frame.height ∅ = 0)
    (a : C.Evaluation G) (dir : DirectedOn (· ≥ ·) G) :
    M.table.Site M.base D i (imageOf M.base R G) (P.stage empty a.label a.good) where
  node := P.body
  injective := fun _ _ nx ny => P.body_inj nx ny
  available := fun _ nx => P.known nx
  allNodes := fun _ hx => P.body_onto hx
  below := fun _ _ nx ny => P.below nx ny
  height := fun _ nx => (P.ht_eq nx).symm
  item := P.level.elem
  level := P.level.mem
  allItems := P.level.onto
  contains := fun _ _ _ => Iff.rfl
  label := ⟨fun j => .inl j.val,fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  named := by
    intro j
    rw [C.named]
    exact j.property
  allLabels := by
    rintro (l|r) hl
    · rw [C.named] at hl
      exact ⟨⟨l,hl⟩,rfl⟩
    · rw [C.named] at hl
      exact False.elim hl
  reads := by
    intro j x y hx lt
    have hy := bot_lt_iff_ne_bot.mp (bot_le.trans_lt lt)
    have ok := P.facts.pair _ (P.known hx) _ (P.known hy)
      ((P.below hx hy).mp lt) _ (a.good j)
    change M.base.Positive (Order.succ i) (imageOf M.base R G)
      ((D (Order.succ i)).test (.inl j.val) (P.body y) (P.body x)) ↔ _
    rw [C.test]
    exact read_signal M.base R dir (a.agrees j) (M.cuts i).hc
      (M.node_count i (P.facts.small _ (P.known hy))) ok _

end Catalogue
end
end Moore.Coding.Data
