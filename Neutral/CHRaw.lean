import Neutral.CHAlias
/-! The book uses raw names. The order on any initial segment is
determined only when we reach it. A final input has small support
and therefore appears after all its labels are already available. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
open Moore.Iteration (readSet positive)
abbrev Bits := Cell → {s : Set Whole // #s ≤ ℵ₁}
abbrev Raw (b : Logic.Claim) := Req b Whole ⊕ Bits

def page (b : Logic.Claim) (k : Stage) : Option (Raw b) :=
  (plan k).bind fun ij => book (Raw b) ij.2

variable {b : Logic.Claim}

theorem raw_size (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (b : Logic.Claim) : #(Raw b) ≤ two := by
  have s : #Whole ≤ two := Plan.size h _
  have t := (aleph0_lt_aleph_one.trans hi).le
  rw [Raw,mk_sum,lift_id,lift_id]
  apply add_le_of_le t (count h s b)
  apply arrow h cell_size
  simp_rw [show ∀ z : Cardinal.{0}, z ≤ ℵ₁ ↔ z < two from fun z => by rw [← succ,Order.lt_succ_iff]]
  exact Moore.Iteration.bounded_sets t le_rfl (power h) s

def available (i : Stage) (s : Set Whole) := ∀ p ∈ s, used p.val ⊆ Iio i

theorem later (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (a : Raw b) (s : Set Whole) (l : #s ≤ ℵ₁) :
    ∃ k, page b k = some a ∧ available k s := by
  let w := ⋃ p : s, used p.val.val
  have low : #w ≤ ℵ₁ := (mk_iUnion_le _).trans ((mul_le_mul' l
    (ciSup_le' fun p : s => (mk_le_aleph0_iff.mpr p.val.small.to_subtype).trans
      aleph0_lt_aleph_one.le)).trans_eq (mul_eq_self aleph0_lt_aleph_one.le))
  obtain ⟨i,t⟩ := Delta.bounded_stage reg (fun j : Stage => {j}) (low.trans_lt hi)
    (fun j _ => mem_iUnion.mpr ⟨j,rfl⟩)
  obtain ⟨j,e⟩ := booked (raw_size h b) a
  obtain ⟨k,g,d⟩ := covered i j
  refine ⟨k,by rw [page,d]; exact e,?_⟩
  intro p m x y
  obtain ⟨z,rfl⟩ := mem_iUnion.mp (t (mem_iUnion.mpr ⟨⟨p,m⟩,y⟩))
  exact z.property.trans_le g

def earlierName (i : Stage) (x : Req b Whole) : Option b.U → Name (Past i) :=
  SmallName.map (fun p : Whole => p.cut i) ∘ SmallName.Tree.name ∘ x

theorem recovers {i : Stage} (x : Req b Whole) (h : available i (union b x)) :
    SmallName.map Plan.send ∘ earlierName i x = SmallName.Tree.name ∘ x := by
  have tree (y : TreeName Whole) (d : available i (supp y)) :
      SmallName.map Plan.send (SmallName.map (fun p : Whole => p.cut i) y.name) = y.name := by
    induction y with
    | node s a t ih =>
      rw [supp] at d
      rw [SmallName.Tree.name,SmallName.map,SmallName.map]
      congr 1
      · funext j
        exact (a j).sameCut (d _ (mem_iUnion.mpr ⟨j,mem_insert _ _⟩))
      · funext j
        exact ih j fun p m => d _ (mem_iUnion.mpr ⟨j,Or.inr m⟩)
  exact funext fun j => tree (x j) fun p m => h p (mem_iUnion.mpr ⟨j,m⟩)

def Reads {i : Stage} [Preorder (Past i)] (a : Bits) (N : Input (Past i)) :=
  ∀ t, atCell N t = readSet ((fun p : Whole => p.cut i) '' (a t).val)

theorem pages (W : Run) (v : W.Valid)
    (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (b : Logic.Claim)
    (c : @ChainCondition two Whole W.last) (M : @Input Whole W.last) :
    ∃ i a, page b i = some (.inr a) ∧
      (∃ N : @Input (Past i) (W.before i), @Reads i (W.before i) a N) ∧
      ∀ N : @Input (Past i) (W.before i), @Reads i (W.before i) a N →
        @UBool.ExtendsInput _ _ (W.before i) W.last (@Cut.map _ _ (W.before i) W.last (Run.initCut v i)) M N := by
  let _ := W.last
  choose s d e using fun t => positive (atCell M t)
  let a : Bits := fun t => ⟨s t,thin c _ (d t)⟩
  have l : #(⋃ t,s t) ≤ ℵ₁ := (mk_iUnion_le _).trans ((mul_le_mul' cell_size
    (ciSup_le' fun t => (a t).property)).trans_eq (mul_eq_self aleph0_lt_aleph_one.le))
  obtain ⟨i,p,r⟩ := later h (b := b) (.inr a) _ l
  let _ := W.before i
  let π := Run.initCut v i
  let D (t) := readSet (π.proj '' (s t))
  have z (t) : atCell M t = BooleanTest.pull π.map (D t) := by
    apply (e t).symm.trans
    apply π.bits
    intro q m
    exact ⟨_,q.sameCut (r _ (mem_iUnion.mpr ⟨t,m⟩))⟩
  obtain ⟨N,u⟩ := π.descend M D z
  have same (t) : atCell M t = BooleanTest.pull π.map (atCell N t) := by
    rcases t with t|⟨j,k⟩
    · exact u.1 t
    exact u.2 j k
  have reads : Reads a N := by
    intro t
    change atCell N t = D t
    have eq := (same t).symm.trans (z t)
    apply Value.ext
    intro q
    have g : (atCell N t).atCond (π.proj (π.send q)) ↔ (D t).atCond (π.proj (π.send q)) :=
      iff_of_eq (congrArg (fun y : Value Whole => y.atCond (π.send q)) eq)
    rwa [π.left] at g
  refine ⟨i,a,p,⟨N,reads⟩,fun Y m => ?_⟩
  have eq : Y = N := atCell_inj (funext fun t => (m t).trans (reads t).symm)
  exact eq.symm ▸ u
end
end Neutral.CH
