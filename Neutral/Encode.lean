import Neutral.Circuit
/-! Encode a countable forest into the precise five tags used by the fixed sentence D. -/
namespace Neutral.Probability
open Moore Moore.Reading MeasureTheory MeasurableSpace Set Code
open scoped Classical
noncomputable section
variable {Ω : Type*} {R : Input Ω} {δ : I}

namespace Label
def src : Label δ → I
  | .history i _ => i.val
  | .ladder d _ _ _ => d
  | _ => Syntax.firstLimit

def dst : Label δ → I
  | .ladder _ _ _ j => j
  | _ => Syntax.firstLimit

def xflag : Label δ → ℕ → Prop
  | .history _ m, k => k = m
  | _,_ => False

def cflag : Label δ → ℕ → Prop
  | .ladder _ _ m _, k => k = m
  | _,_ => False

theorem xpos {g : Label δ} {k : ℕ} (h : g.xflag k) : g.src < δ := by
  cases g <;> simp [xflag] at h
  rename_i i k
  exact i.property

theorem cpos {g : Label δ} {k : ℕ} (h : g.cflag k) : AtLimit g.src := by
  cases g <;> simp [cflag] at h
  assumption

end Label

structure Tape (g : ℕ → Label δ) where
  v : ℕ → I
  down : ∀ i, ∀ ξ < v i, ∃ n, v n = ξ
  source : ∀ i, ∃ n, v n = (g i).src
  target : ∀ i, ∃ n, v n = (g i).dst

namespace Tape
theorem exists_tape (g : ℕ → Label δ) : Nonempty (Tape g) := by
  let S := range (fun i => (g i).src) ∪ range (fun i => (g i).dst)
  obtain ⟨b,h⟩ := Reading.bound (s := S) ((countable_range _).union (countable_range _))
  have u : (Iio b).Nonempty := ⟨_,h _ (.inl ⟨0,rfl⟩)⟩
  obtain ⟨v,hv⟩ := (Branches.initial_countable b).exists_eq_range u
  have cover (ξ : I) (k : ξ < b) : ∃ n, v n = ξ := by
    change ξ ∈ range v
    rw [← hv]
    exact k
  refine ⟨v,?_,fun i => cover _ (h _ (.inl ⟨i,rfl⟩)),fun i => cover _ (h _ (.inr ⟨i,rfl⟩))⟩
  intro i ξ l
  apply cover _ (l.trans _)
  change v i ∈ Iio b
  rw [hv]
  exact mem_range_self _

variable {g : ℕ → Label δ} (T : Tape g) (E : ℕ → ℕ → Prop)
def data : ℕ → ℕ → ℕ → Prop
  | 0,i,j => T.v j < T.v i
  | 1,i,_ => g i = .on
  | 2,i,j => E i j
  | 3,i,j => T.v j.unpair.1 = (g i).src ∧ (g i).xflag j.unpair.2
  | 4,i,j => T.v j.unpair.1 = (g i).src ∧ (g i).cflag j.unpair.2.unpair.1 ∧
    T.v j.unpair.2.unpair.2 = (g i).dst
  | _,_,_ => False

def real : Word := fun n =>
  decide (T.data E n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2)

@[simp] theorem get (a i j : ℕ) : bit (T.real E) a i j ↔ T.data E a i j := by
  simp [bit,real]

theorem valid (ρ : ℕ → I) (h : ∀ i j, E i j → ρ j < ρ i) :
    Valid (T.real E) δ T.v ρ := by
  simp only [Valid, Collapse,xTest,cTest,get,data,Nat.unpair_pair]
  refine ⟨?_,h,?_,?_⟩
  · intro i ξ
    constructor
    · intro l
      obtain ⟨n,rfl⟩ := T.down i ξ l
      exact ⟨n,l,rfl⟩
    · rintro ⟨n,l,rfl⟩
      exact l
  · rintro i j k ⟨e,hx⟩
    rw [e]
    exact Label.xpos hx
  · rintro i j k m ⟨e,hc,_⟩
    rw [e]
    exact Label.cpos hc

theorem leaf_eval (R : Input Ω) (x : Ω) (i : ℕ) :
    Leaf (R.C x) (past (R.X x) δ) (T.real E) T.v i ↔ (g i).eval R x := by
  obtain ⟨j,hj⟩ := T.source i
  obtain ⟨l,hl⟩ := T.target i
  simp only [Leaf,xTest,cTest,get,data,Nat.unpair_pair,past]
  cases h : g i with
  | off => simp [Label.eval,Label.xflag,Label.cflag]
  | on => simp [Label.eval]
  | history a m =>
    rw [h] at hj
    simp only [Label.eval,Label.src,Label.xflag,Label.cflag] at hj ⊢
    constructor
    · rintro (e|⟨q,k,⟨e,rfl⟩,_,ok⟩|⟨_,_,_,⟨_,f,_⟩,_⟩)
      · contradiction
      · rwa [e] at ok
      · contradiction
    · exact fun ok => .inr (.inl ⟨j,m,⟨hj,rfl⟩,hj.symm ▸ a.property,by rw [hj]; exact ok⟩)
  | ladder d p m a =>
    rw [h] at hj hl
    simp only [Label.eval,Label.src,Label.dst,Label.xflag,Label.cflag] at hj hl ⊢
    constructor
    · rintro (e|⟨_,_,⟨_,f⟩,_⟩|⟨q,k,r,⟨e,rfl,t⟩,ok⟩)
      · contradiction
      · contradiction
      · rwa [e,t] at ok
    · exact fun ok => .inr (.inr ⟨j,m,l,⟨hj,rfl,hl⟩,by rw [hj,hl]; exact ok⟩)
end Tape
end
end Neutral.Probability
