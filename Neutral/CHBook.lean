import Neutral.TreeCount
/-! Every old prefix has room to list both kinds of request. The indexing
of later stages is chosen before constructing any prefix. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]

abbrev Stage := Index two
abbrev Task (b : Logic.Claim) (P : Type) [Preorder P] := Req b P ⊕ Input P
abbrev Cell := (I × ℕ × I) ⊕ (I × ℕ)
theorem cell_size : #Cell ≤ ℵ₁ := by
  have t : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ := aleph0_lt_aleph_one.le
  have a : #I ≤ ℵ₁ := Branches.level_card.le
  have n := mk_nat.le.trans t
  rw [Cell,mk_sum,lift_id,lift_id]
  exact add_le_of_le t (Continuum.Iteration.ListName.prod t a (Continuum.Iteration.ListName.prod t n a))
    (Continuum.Iteration.ListName.prod t a n)

def atCell (N : Input P) : Cell → Value P := Sum.elim N.C (Function.uncurry N.X)
theorem atCell_inj : Function.Injective (atCell (P := P)) := by
  rintro ⟨c,g,x⟩ ⟨d,h,y⟩ e
  have u : c = d := funext fun a => congrFun e (.inl a)
  have v : x = y := funext fun i => funext fun k => congrFun e (.inr (i,k))
  subst d y
  rfl

theorem task_size (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (s : #P ≤ two)
    (cc : ChainCondition two P) (b : Logic.Claim) : #(Task b P) ≤ two := by
  have l := (aleph0_lt_aleph_one.trans hi).le
  rw [Task,mk_sum,lift_id,lift_id]
  exact add_le_of_le l (count h s b) ((mk_le_of_injective atCell_inj).trans
    (Moore.Iteration.names_bound l le_rfl (power h) s cc (cell_size.trans_lt hi)))

theorem slots {A : Type} (s : #A ≤ two) : Nonempty (A ↪ Stage) :=
  (le_def ..).mp (s.trans_eq (mk_ord_toType _).symm)

def book (A : Type) : Stage → Option A :=
  if h : #A ≤ two then Function.partialInv (Classical.choice (slots h) : A ↪ Stage) else fun _ => none

theorem booked {A : Type} (h : #A ≤ two) (a : A) : ∃ j, book A j = some a := by
  rw [book,dite_eq_left h]
  exact ⟨_,Function.partialInv_left (Classical.choice (slots h)).injective a⟩

theorem triples : #(Stage × Stage × Stage) ≤ two := by
  have l := (aleph0_lt_aleph_one.trans hi).le
  have a : #Stage ≤ two := (mk_ord_toType _).le
  exact Continuum.Iteration.ListName.prod l a (Continuum.Iteration.ListName.prod l a a)

def slot := Classical.choice (slots triples)
def plan (k : Stage) := (Function.partialInv slot k).map fun a => (a.1,a.2.1)

theorem covered (i j : Stage) : ∃ k, i ≤ k ∧ plan k = some (i,j) := by
  suffices ∃ l, i ≤ slot (i,j,l) by
    obtain ⟨l,h⟩ := this
    exact ⟨_,h,by rw [plan,Function.partialInv_left slot.injective]; rfl⟩
  by_contra! t
  let f (l : Stage) : Iio i := ⟨_,t l⟩
  have inj : Function.Injective f := fun x y e =>
    congrArg (fun a => a.2.2) (slot.injective (congrArg Subtype.val e))
  exact (Index.small i).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))

end
end Neutral.CH
