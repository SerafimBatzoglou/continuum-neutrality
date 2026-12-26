import Neutral.WFinish
/-! The input for ALM isomorphisms uses a transitive domain that
contains the graph, hence in particular its transitive closure suffices.
The agreement set is assumed closed and unbounded as printed. -/
namespace Neutral.ALM
open Moore Moore.Reading Logic Cardinal Set
noncomputable section

structure Iso (r : Word) (g : Key) (δ : I) where
  carrier : Set V
  closed : ∀ x ∈ carrier, ∀ y ∈ x, y ∈ carrier
  contains : ∀ x, graph g δ x → x ∈ carrier
  e : ℕ ≃ carrier
  relation : ∀ i j, (e i).val ∈ (e j).val ↔ link r i j
  distinguished : ∀ i, graph g δ (e i).val ↔ r (2*i+1) = true

theorem Iso.present {r : Word} {g : Key} {δ : I} (w : Iso r g δ) : presents r g δ := by
  refine ⟨fun i => (w.e i).val,?_,?_⟩
  · intro j x
    constructor
    · intro h
      obtain ⟨i,t⟩ := w.e.surjective ⟨x,w.closed _ (w.e j).property _ h⟩
      have e : (w.e i).val = x := congrArg Subtype.val t
      exact ⟨i,(w.relation _ _).mp (by rw [e]; exact h),e⟩
    rintro ⟨i,m,rfl⟩
    exact (w.relation i j).mpr m
  intro x
  constructor
  · intro h
    obtain ⟨i,t⟩ := w.e.surjective ⟨x,w.contains x h⟩
    have e : (w.e i).val = x := congrArg Subtype.val t
    exact ⟨i,(w.distinguished i).mp (by rw [e]; exact h),e⟩
  rintro ⟨i,m,rfl⟩
  exact (w.distinguished i).mpr m

structure Club (S : Set I) : Prop where
  high : ∀ i, ∃ j > i, j ∈ S
  closed : ∀ δ, AtLimit δ → (∀ i < δ, ∃ j < δ, i < j ∧ j ∈ S) → δ ∈ S

theorem meet {S : Set I} (h : Club S) (k : I) : ∃ δ > k, AtLimit δ ∧ δ ∈ S := by
  choose f l m using h.high
  obtain ⟨δ,a,b,c⟩ := Probability.Input.above f k
  exact ⟨δ,a,b,h.closed δ b fun i u => ⟨f i,c i u,l i,m i⟩⟩

structure Manuscript (a b : Claim) where
  codes : LadderTable → Address → Stream → Prop
  one : a.TrueIn → ∀ C, GoodLadder C → ∀ g : Key, ∃ i f,
    codes C i f ∧ ∀ δ, AtLimit δ → Nonempty (Iso (f δ) g δ)
  agree : ∀ C, GoodLadder C → ∀ i f h, codes C i f → codes C i h →
    ∃ S, Club S ∧ ∀ δ ∈ S, f δ = h δ
  joint : a.TrueIn → b.TrueIn → Cardinal.continuum.{0} = 2 ^ ℵ₁

def Manuscript.inputs {a b : Claim} (h : Manuscript a b) : Inputs a b where
  codes := h.codes
  psiOne := by
    intro u C l g
    obtain ⟨i,f,c,e⟩ := h.one u C l g
    exact ⟨i,f,c,fun δ m => (e δ m).elim fun j => j.present⟩
  agreement := by
    intro C l i f g m n k
    obtain ⟨S,w,e⟩ := h.agree C l i f g m n
    obtain ⟨δ,a,b,t⟩ := meet w k
    exact ⟨δ,a,b,e δ t⟩
  prop23 := h.joint

end
end Neutral.ALM
