import Neutral.CHNames
/-! A name is determined by the labels on finite paths through its tree.
Its support has size at most ω₁. All inputs of one fixed Π₂ sentence are
therefore covered by an ω₂-long book in each small prefix. -/
namespace Neutral.CH
open Moore Continuum Continuum.Iteration.ListName Cardinal Set SmallName
open scoped Classical
noncomputable section
variable {P R : Type}

abbrev Mu := Index ℵ₁
def read : TreeName P → List Mu → Option P
  | _,[] => none
  | .node s a t,i::l => if h : i ∈ s then
      if l = [] then some (a ⟨i,h⟩) else read (t ⟨i,h⟩) l
    else none

theorem read_inj : Function.Injective (read (P := P)) := by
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

def supp : TreeName P → Set P
  | .node _ a t => ⋃ i, insert (a i) (supp (t i))

theorem support (x : TreeName P) : #(supp x) ≤ ℵ₁ := by
  induction x with
  | node s a t ih =>
    rw [supp]
    apply (mk_iUnion_le _).trans
    apply (mul_le_mul' ((mk_set_le s).trans (mk_ord_toType _).le) _).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le)
    apply ciSup_le'
    intro i
    exact (mk_insert_le ..).trans (add_le_of_le aleph0_lt_aleph_one.le (ih i)
      (one_le_aleph0.trans aleph0_lt_aleph_one.le))

theorem retract (f : P → R) (x : TreeName R) (s : supp x ⊆ range f) :
    ∃ y : TreeName P, SmallName.map f y.name = x.name := by
  induction x with
  | node u b t ih =>
    rw [supp] at s
    have sub := iUnion_subset_iff.mp s
    choose a ha using fun i => sub i (mem_insert _ _)
    choose y hy using fun i => ih i ((subset_insert _ _).trans (sub i))
    refine ⟨.node u a y,?_⟩
    rw [Tree.name,SmallName.map,Tree.name]
    congr 1
    · exact funext ha
    exact funext hy

theorem power (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (ρ) (l : ρ < two) : two ^ ρ ≤ two := by
  have a : ρ ≤ ℵ₁ := Order.lt_succ_iff.mp (l.trans_eq succ.symm)
  apply (power_le_power_left (aleph0_pos.trans (aleph0_lt_aleph_one.trans hi)).ne' a).trans
  rw [← h,← power_mul,mul_eq_self aleph0_lt_aleph_one.le]

theorem arrow {A B : Type} (h : (2 : Cardinal.{0}) ^ ℵ₁ = two)
    (s : #A ≤ ℵ₁) (b : #B ≤ two) : #(A → B) ≤ two := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right b).trans (power h _ (s.trans_lt hi))

theorem count (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (s : #P ≤ two) (b : Logic.Claim) :
    #(Req b P) ≤ two := by
  have : Infinite Mu := aleph0_le_mk_iff.mp
    (aleph0_lt_aleph_one.le.trans (mk_ord_toType _).ge)
  refine arrow h (mk_lt_aleph0.le.trans aleph0_lt_aleph_one.le)
    ((mk_le_of_injective read_inj).trans (arrow h ?_ ?_))
  · rw [mk_list_eq_mk,Mu,Index,mk_ord_toType]
  · exact option (aleph0_lt_aleph_one.trans hi).le s

def union (b : Logic.Claim) (x : Req b P) := ⋃ i, supp (x i)
theorem union_le {b : Logic.Claim} (x : Req b P) : #(union b x) ≤ ℵ₁ :=
  (mk_iUnion_le _).trans ((mul_le_mul' (mk_lt_aleph0.le.trans aleph0_lt_aleph_one.le)
    (ciSup_le' fun i => support (x i))).trans_eq (mul_eq_self aleph0_lt_aleph_one.le))

end
end Neutral.CH
