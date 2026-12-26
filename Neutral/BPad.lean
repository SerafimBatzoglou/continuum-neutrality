import Neutral.BResidual
/-! The tree hypothesis is only for height and size ω₁. A distinguished
node present at every level guarantees both requirements under ccc. -/
namespace Neutral.BName
open Moore Moore.Branches Moore.PhiTree Set
open Continuum (Value CCC)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {T : Input P}
  {f : P → Node → ℕ → Prop} {p q : P} {t x y z : Node} {n : ℕ}

def FullHeight (P : Type) [Preorder P] :=
  ∀ T : Input P, TreeLaw T → (∀ i, ∃ a, ∀ p, Live T p (i,a)) → ∃ f, BColor T f

def slot : Option Level ≃ Level :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_option,level_card,
    Cardinal.add_one_eq Cardinal.aleph0_lt_aleph_one.le]))

def old (x : Node) : Node := (x.1,slot (some x.2))
def fresh (i : Level) : Node := (i,slot none)

theorem split (x : Node) : (∃ y, x = old y) ∨ ∃ i, x = fresh i := by
  obtain ⟨i,j⟩ := x
  obtain ⟨_|k,rfl⟩ := slot.surjective j
  · exact .inr ⟨i,rfl⟩
  exact .inl ⟨(i,k),rfl⟩

def lift (T : Input P) : Input P
  | .inl x => match slot.symm x.2 with
    | none => Value.const _ True
    | some j => T (.inl (x.1,j))
  | .inr (x,y) => match slot.symm x.2,slot.symm y.2 with
    | none,none => Value.const _ (x.1 ≤ y.1)
    | some i,some j => T (.inr ((x.1,i),(y.1,j)))
    | _,_ => Value.const _ False

@[simp] theorem active (T : Input P) (p : P) (x) : Live (lift T) p (old x) ↔ Live T p x := by
  simp [Live,old,lift]
@[simp] theorem spine (T : Input P) (p : P) (i) : Live (lift T) p (fresh i) := by
  simp [Live,fresh,lift,Value.const]
@[simp] theorem left (T : Input P) (p : P) (x y) :
    Rel (lift T) p (old x) (old y) ↔ Rel T p x y := by
  simp [PhiTree.Rel,old,lift]
@[simp] theorem right (T : Input P) (p : P) (i j) :
    Rel (lift T) p (fresh i) (fresh j) ↔ i ≤ j := by
  simp [PhiTree.Rel,fresh,lift,Value.const]
@[simp] theorem off (T : Input P) (p : P) (x i) : ¬ Rel (lift T) p (old x) (fresh i) := by
  simp [PhiTree.Rel,old,fresh,lift,Value.const]
@[simp] theorem off' (T : Input P) (p : P) (x i) : ¬ Rel (lift T) p (fresh i) (old x) := by
  simp [PhiTree.Rel,old,fresh,lift,Value.const]

theorem legal (u : TreeLaw T) : TreeLaw (lift T) where
  refl := by
    intro p x h
    rcases split x with ⟨x,rfl⟩|⟨i,rfl⟩ <;> simp at h ⊢
    exact u.refl h
  dom := by
    intro p x y h
    rcases split x with ⟨x,rfl⟩|⟨i,rfl⟩ <;> rcases split y with ⟨y,rfl⟩|⟨j,rfl⟩ <;>
      simp at h ⊢
    exact u.dom h
  mono := by
    intro p x y h
    rcases split x with ⟨x,rfl⟩|⟨i,rfl⟩ <;> rcases split y with ⟨y,rfl⟩|⟨j,rfl⟩ <;>
      simp at h
    · exact u.mono (x := x) (y := y) h
    exact h
  trans := by
    intro p x y z h g
    rcases split x with ⟨x,rfl⟩|⟨i,rfl⟩ <;> rcases split y with ⟨y,rfl⟩|⟨j,rfl⟩ <;>
      rcases split z with ⟨z,rfl⟩|⟨k,rfl⟩ <;> simp at h g ⊢
    · exact u.trans h g
    exact h.trans g
  unique := by
    intro p x y z h g e
    rcases split x with ⟨x,rfl⟩|⟨i,rfl⟩ <;> rcases split y with ⟨y,rfl⟩|⟨j,rfl⟩ <;>
      rcases split z with ⟨z,rfl⟩|⟨k,rfl⟩ <;> simp at h g
    · exact congrArg old (u.unique h g e)
    exact congrArg fresh e
  pred := by
    intro p x a i l
    rcases split x with ⟨x,rfl⟩|⟨j,rfl⟩
    · obtain ⟨q,k,y,e,r⟩ := u.pred ((active ..).mp a) i l
      exact ⟨q,k,old y,e,(left ..).mpr r⟩
    exact ⟨p,le_rfl,fresh i,rfl,(right ..).mpr l⟩

theorem colored (h : FullHeight P) : Colored P := by
  intro T d
  obtain ⟨f,B⟩ := h _ (legal d) fun i => ⟨slot none,fun p => spine _ _ i⟩
  refine ⟨fun p x => f p (old x),fun p x => B.dense _ _,fun k => B.down k,
    fun a b => B.single a b,?_⟩
  intro p x y z n a b u v w l
  exact (left ..).mp (B.fork ((left ..).mpr a) ((left ..).mpr b) u v w l)

end
end Neutral.BName
