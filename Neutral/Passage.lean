import Neutral.Component
/-! The rectangles required of a path name and the use of those
rectangles by the filter. The latter uses no closedness or size
assumption in the new model. -/
namespace Neutral.Split
open Moore Moore.PhiTree Moore.Branches Set
noncomputable section
variable {P A : Type} [Preorder P] {T : Input P}

def unionList (T : Input P) (G : Set (Stage T A)) : Listing P :=
  fun i p x => ∃ a ∈ G, Listed T a i p x

theorem union_entries {G : Set (Stage T A)} (h : DirectedOn (· ≥ ·) G) :
    Entries T (unionList T G) := by
  constructor
  rintro i p x ⟨a,k,w,m,t⟩
  have e : unionList T G i = Listed T a i := by
    funext q y
    apply propext
    constructor
    · rintro ⟨b,l,v,n,d⟩
      obtain ⟨c,_,u,r⟩ := h a k b l
      have s := c.fn ((show a.s ⊆ c.s from u) m) ((show b.s ⊆ c.s from r) n)
      exact ⟨w,m,s.symm ▸ d⟩
    exact fun d => ⟨a,k,d⟩
  rw [e]
  exact entry ⟨w,m,t⟩

def stepHit (T : Input P) (B : Stage T A → Decision P) (p : P) (a : Stage T A) :=
  ∃ q ≤ p, ∃ i, ∀ c ≤ a, ∀ r ≤ q, ∀ x, B c r x → Listed T c i r x

theorem dense (e : Exhaust T A) {a p} {B : Stage T A → Decision P} (n : Name T a p B) :
    ∀ b ≤ a, ∃ c ≤ b, stepHit T B p c := by
  intro b l
  apply e b p B
  exact ⟨fun u => n.down (u.trans l),fun d t => n.dense d (t.trans l),
    fun u => n.live (u.trans l),fun u => n.chain (u.trans l)⟩

def Hits (T : Input P) (G : Set (Stage T A)) :=
  ∀ p D, Path T p D → ∃ B : Stage T A → Decision P,
    (∀ r ≤ p, ∀ x, D r x → ∃ c ∈ G, ∀ d ∈ G, d ≤ c → B d r x) ∧
      ∃ a ∈ G, stepHit T B p a

theorem complete {G : Set (Stage T A)} (h : DirectedOn (· ≥ ·) G) (m : Hits T G) :
    Complete T (unionList T G) := by
  refine ⟨(union_entries h).entry,?_⟩
  intro p D t
  obtain ⟨B,u,a,v,q,l,i,f⟩ := m p D t
  refine ⟨q,l,i,?_⟩
  intro r k x z
  obtain ⟨c,w,g⟩ := u r (k.trans l) x z
  obtain ⟨d,o,s,y⟩ := h a v c w
  exact ⟨d,o,f d s r k x (g d o y)⟩

end
end Neutral.Split
