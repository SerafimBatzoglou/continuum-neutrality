import Neutral.Collapse
import Neutral.LinkedCube
import Moore.PhiInput
/-! Exhaustion on the closed factor stated on names. Every path
name is locally covered by one fixed listed entry. -/
namespace Neutral.Split
open Moore Moore.Branches Moore.Fiber Moore.PhiTree Set
open Continuum (CCC Compatible Incompatible)
open scoped Classical
noncomputable section
variable {P D : Type} [Preorder P] [Preorder D]
variable {T : Input P} {p : P} {d : D} {B : D → Decision P}

structure Route (T : Input P) where
  base : P
  W : Decision P
  path : Path T base W

variable {A : Type}
abbrev Stage (T : Input P) (A : Type) := Collapse (Option (Route T ⊕ A))

def decode (T : Input P) (A : Type) : Option (Route T ⊕ A) → Decision P
  | some (.inl r) => normalize r.base r.W
  | _ => fun _ _ => False

def Listed (T : Input P) (a : Stage T A) (i : Level) (q : P) (x : Node) :=
  ∃ w, (i,w) ∈ a.s ∧ decode T A w q x

theorem Listed.down {a b : Stage T A} {i q x} (m : Listed T a i q x) (l : b ≤ a) :
    Listed T b i q x := by
  obtain ⟨w,u,v⟩ := m
  exact ⟨w,(show a.s ⊆ b.s from l) u,v⟩

theorem entry {a : Stage T A} {i q x} (m : Listed T a i q x) :
    Path T q (Listed T a i) := by
  obtain ⟨w,u,v⟩ := m
  have e : Listed T a i = decode T A w := by
    ext r y
    exact ⟨fun ⟨z,g,h⟩ => a.fn g u ▸ h,fun h => ⟨w,u,h⟩⟩
  rw [e]
  rcases w with _|r|y
  · contradiction
  · exact r.path.normalize_entry v.1
  contradiction

def Exhaust (T : Input P) (A : Type) :=
  ∀ (a : Stage T A) (p : P) (B : Stage T A → Decision P), Name T a p B →
    ∃ b ≤ a, ∃ q ≤ p, ∃ i, ∀ c ≤ b, ∀ r ≤ q, ∀ x, B c r x → Listed T c i r x

theorem exhausted (law : TreeLaw T) (cc : CCC P) (link : Linked P)
    (big : Cardinal.aleph 1 < Cardinal.continuum.{0}) : Exhaust T A := by
  intro a p B N
  obtain ⟨b,t,q,l,W,g,j⟩ := N.old law Collapse.closed cc link big
  obtain ⟨c,k,i,h⟩ := b.hit (some (.inl ⟨q,W,g⟩))
  refine ⟨c,k.trans t,q,l,i,?_⟩
  intro e v r u x s
  exact Listed.down ⟨_,h,u,fun y f => ⟨y,le_rfl,g.down u f (j _ (v.trans k) r u x s)⟩⟩ v

open Random Cardinal
theorem cube_exhausted {J : Type} (sz : #J ≤ ℵ₁) (big : ℵ₁ < continuum.{0})
    {T : Input (Condition (cube J))} (law : TreeLaw T) : Exhaust T A :=
  exhausted law (Condition.ccc _) (linked sz) big

end
end Neutral.Split
