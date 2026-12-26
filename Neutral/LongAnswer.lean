import Neutral.ShortDomain
/-! As in Neutral.CHNames, carry a response by a complete
projection. The witness must have strict hereditary branching. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

open Ordinal
def ordName (big : ℵ₁ < θ) (p : P) (β : Ordinal.{0}) (h : β ≤ ω₁) : SmallName θ P :=
  .node β.ToType ((mk_toType β).le.trans ((Ordinal.card_le_card h).trans_eq (card_omega 1)) |>.trans big.le)
    (fun _ => p) (fun i => ordName big p i.toOrd.val (i.toOrd.property.le.trans h))
termination_by β
decreasing_by exact i.toOrd.property

variable (big : ℵ₁ < θ) [Preorder P] [Preorder R]
omit [Preorder P] [Preorder R] in
theorem ord_map (g : P → R) (p : P) (β : Ordinal.{0}) (h : β ≤ ω₁) :
    SmallName.map g (ordName big p β h) = ordName big (g p) β h := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ordName,SmallName.map,ordName]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

theorem ord_eq [Nonempty P] {p : P} (u : ∀ q, q ≤ p) (β : Ordinal.{0}) (h : β ≤ ω₁) :
    (ordName big p β h).interpretation = ground P β := by
  have e : Value.cone p = ⊤ := top_unique fun _ _ q _ => ⟨q,le_rfl,u _⟩
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ordName,interpretation,ground_eq,family,e]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

def layout (big : ℵ₁ < θ) (b : Logic.Claim) (p : P) (u : Option b.U → SmallName θ P) (v : b.E → SmallName θ P) :
    Unit ⊕ Option b.U ⊕ b.E → SmallName θ P :=
  Sum.elim (fun _ => ordName big p ω₁ le_rfl) (Sum.elim u v)

def Answer (big : ℵ₁ < θ) (b : Logic.Claim) (p : P) (u : Option b.U → SmallName θ P) :=
  ∀ q : P, ∃ r ≤ q, ∃ v, (∀ i, Narrow (v i)) ∧ SmallName.check b.sentence.matrix (layout big b p u v) r

variable {b : Logic.Claim}

theorem carry (π : Extension P R) (p : P) (u : Option b.U → SmallName θ P) (a : Answer big b p u) :
    Answer big b (π.send p) (SmallName.map π.send ∘ u) := by
  intro r
  obtain ⟨q,l,v,n,m⟩ := a (π.proj r)
  obtain ⟨s,k,g⟩ := π.lift r q l
  refine ⟨s,k,SmallName.map π.send ∘ v,fun i => (n i).map _,?_⟩
  have eq : layout big b (π.send p) (SmallName.map π.send ∘ u) (SmallName.map π.send ∘ v) =
      SmallName.map π.send ∘ layout big b p u v := by
    funext i
    rcases i with _|(_|_)
    · exact (ord_map ..).symm
    · rfl
    · rfl
  rw [eq,π.check_iff,g]
  exact m


end
end Neutral.Long
