import Neutral.LongClaim
import Neutral.LongBook
/-! Sparse graph of a tree with branching strictly below θ.
Together with the ground chain condition this is the replacement
for the ω₂-cc scheduling used at the B end. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

def read : SmallName.Tree θ P → List (Stage θ) → Option P
  | _,[] => none
  | .node s a t,i::l => if h : i ∈ s then
      if l = [] then some (a ⟨i,h⟩) else read (t ⟨i,h⟩) l
    else none

theorem read_inj : Function.Injective (read (P := P) (θ := θ)) := by
  intro x
  induction x with
  | node s a t ih =>
    rintro ⟨u,b,y⟩ e
    have first (i) := congrFun e [i]
    have eq : s = u := by
      ext i
      have d := first i
      by_cases m : i ∈ s <;> by_cases n : i ∈ u <;> simp [read,m,n] at *
    subst u
    have ab : a = b := by
      funext i
      simpa only [read,dite_eq_left i.property,ite_true,Option.some.injEq] using first i.val
    have ty : t = y := by
      funext i
      apply ih i
      funext l
      cases l with
      | nil => simp [read]
      | cons j l =>
        simpa only [read,dite_eq_left i.property,List.cons_ne_nil,ite_false] using
          congrFun e (i.val::j::l)
    rw [ab,ty]


abbrev Point (θ : K) (P : Type) := List (Stage θ) × P
def graph (t : SmallName.Tree θ P) : Set (Point θ P) :=
  {z | read t z.1 = some z.2}

theorem graph_small (h : θ.IsInaccessible) (t : SmallName.Tree θ P) (m : Narrow t.name) :
    #(graph t) < θ := by
  induction t with
  | node s a t ih =>
    rw [Tree.name,Narrow] at m
    let add (i : s) (z : Point θ P) : Point θ P := (i.val :: z.1, z.2)
    let E (i : s) := insert ([i.val],a i) (add i '' graph (t i))
    have few (i) : #(E i) < θ :=
      (mk_insert_le ..).trans_lt (add_lt_of_lt h.aleph0_lt.le
        (mk_image_le.trans_lt (ih i (m.2 i))) (one_lt_aleph0.trans h.aleph0_lt))
    refine (mk_le_mk_of_subset ?_).trans_lt (Moore.ChainCondition.small_union h.isRegular m.1 few)
    rintro ⟨(_|⟨i,l⟩),x⟩ e
    · contradiction
    change read (.node s a t) (i::l) = some x at e
    rw [read] at e
    split at e
    next u =>
      refine mem_iUnion.mpr ⟨⟨i,u⟩,?_⟩
      split at e
      next z =>
        subst l
        exact .inl (Prod.ext rfl (Option.some.inj e).symm)
      exact .inr ⟨(l,x),e,rfl⟩
    contradiction

theorem graph_injective : Function.Injective (graph (θ := θ) (P := P)) := by
  intro t v h
  apply read_inj
  funext l
  have eq (x) : read t l = some x ↔ read v l = some x :=
    show (l,x) ∈ graph t ↔ (l,x) ∈ graph v by rw [h]
  cases a : read t l with
  | some x => exact ((eq x).mp a).symm
  | none =>
    cases b : read v l with
    | none => rfl
    | some x => exact a.symm.trans ((eq x).mpr b)

theorem raw_size (h : θ.IsInaccessible) (s : #P ≤ θ) : #(RawTree θ P) ≤ θ := by
  have : Infinite (Stage θ) := aleph0_le_mk_iff.mp (h.aleph0_lt.le.trans (mk_ord_toType θ).ge)
  have k : #(Point θ P) ≤ θ := by
    rw [Point,mk_prod,lift_id,lift_id,mk_list_eq_mk,mk_ord_toType]
    exact (mul_le_mul' le_rfl s).trans_eq (mul_eq_self h.aleph0_lt.le)
  let f (x : RawTree θ P) := (⟨_,graph_small h x.val x.property⟩ : {A : Set (Point θ P) // #A < θ})
  exact (mk_le_of_injective (f := f) (fun _ _ e => Subtype.ext
    (graph_injective (congrArg Subtype.val e)))).trans (sets h k)

theorem qsize (h : θ.IsInaccessible) (s : #P ≤ θ) (b : Logic.Claim) :
    #(Question θ b P) ≤ θ := by
  rw [Question,mk_arrow,lift_id,lift_id]
  exact (power_le_power_right (raw_size h s)).trans (powers h _ (mk_lt_aleph0.trans h.aleph0_lt))

def support (x : RawTree θ P) := Prod.snd '' graph x.val
def scope {b : Logic.Claim} (x : Question θ b P) := ⋃ i, support (x i)

theorem scoped_size (h : θ.IsInaccessible) {b : Logic.Claim} (x : Question θ b P) :
    #(scope x) < θ :=
  Moore.ChainCondition.small_union h.isRegular (mk_lt_aleph0.trans h.aleph0_lt)
    fun i => mk_image_le.trans_lt (graph_small h _ (x i).property)

end
end Neutral.Long
