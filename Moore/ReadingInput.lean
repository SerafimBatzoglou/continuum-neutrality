import Moore.HReading
import Moore.Exact

/-!
# Universal ladder inputs

A row of comparisons for a total ordinal-valued ladder table is either
empty (value at least ω₁) or an open final interval above a countable ordinal.
The bounded guard also requires the ladder axioms at every limit.
-/
namespace Moore.Reading.Check
open Ordinal Moore.Syntax Set
open scoped Classical
noncomputable section

def IsTable (P : Table) : Prop :=
  (∀ d n, (∀ i, ¬P d n i) ∨ ∃ j, ∀ i, P d n i ↔ j < i) ∧
  ∀ d, Limit d → Ladder P d

theorem limit_iff {d : I} : Limit d ↔ Order.IsSuccLimit d.toOrd.val := by
  constructor
  · rintro ⟨⟨i,hi⟩,h⟩
    refine ⟨fun hmin => ?_,Order.isSuccPrelimit_of_succ_lt ?_⟩
    · have lt : i.toOrd.val < d.toOrd.val := ToType.mk.symm.strictMono hi
      exact lt.not_ge (hmin lt.le)
    intro a ha
    have e := index_val (ha.trans d.toOrd.property)
    obtain ⟨j,hj,hj'⟩ := h (index a) (ToType.mk.symm.lt_iff_lt.mp (e.trans_lt ha))
    have lt : a < j.toOrd.val := e.symm.trans_lt (ToType.mk.symm.strictMono hj)
    exact (Order.succ_le_of_lt lt).trans_lt (ToType.mk.symm.strictMono hj')
  · intro h
    have eq := index_val (show (0 : O) < ω₁ from omega_pos 1)
    refine ⟨⟨index 0,ToType.mk.symm.lt_iff_lt.mp (eq.trans_lt h.pos)⟩,?_⟩
    intro i hi
    have lt := h.succ_lt (show i.toOrd.val < d.toOrd.val from ToType.mk.symm.strictMono hi)
    have e := index_val (lt.trans d.toOrd.property)
    exact ⟨index (Order.succ i.toOrd.val),ToType.mk.symm.lt_iff_lt.mp ((Order.lt_succ i.toOrd.val).trans_eq e.symm),
      ToType.mk.symm.lt_iff_lt.mp (e.trans_lt lt)⟩

theorem good_iff {C : LadderTable} : IsTable (table C) ↔ GoodLadder C := by
  constructor
  · intro h δ hδ hl
    have e := index_val hδ
    have h' : Order.IsSuccLimit (index δ).toOrd.val := e.symm ▸ hl
    have j := ladder_iff.mp (h.2 (index δ) (limit_iff.mpr h'))
    rwa [e] at j
  · intro h
    refine ⟨?_,fun d hd => ladder_iff.mpr (h _ d.toOrd.property (limit_iff.mp hd))⟩
    intro d n
    by_cases hlt : C d.toOrd.val n < ω₁
    · refine Or.inr ⟨index (C d.toOrd.val n),fun i => ?_⟩
      exact (show C d.toOrd.val n < i.toOrd.val ↔
        (index (C d.toOrd.val n)).toOrd.val < i.toOrd.val by rw [index_val hlt]).trans
          ToType.mk.symm.lt_iff_lt
    exact Or.inl fun i hi => hlt (lt_trans hi i.toOrd.property)

theorem IsTable.realize {P : Table} (h : IsTable P) :
    ∃ C : LadderTable, GoodLadder C ∧ table C = P := by
  have ex (d : I) (n : ℕ) : ∃ z : O, ∀ i : I, z < i.toOrd.val ↔ P d n i := by
    rcases h.1 d n with he|⟨j,hj⟩
    · exact ⟨ω₁,fun i => iff_of_false (not_lt_of_ge i.toOrd.property.le) (he i)⟩
    · exact ⟨j.toOrd.val,fun i => ToType.mk.symm.lt_iff_lt.trans (hj i).symm⟩
  choose C hc using ex
  let D : LadderTable := fun z => C (index z)
  have e : table D = P := by
    funext d n i
    have eq : index d.toOrd.val = d := ToType.mk.symm.injective
      (Subtype.ext (index_val d.toOrd.property))
    unfold table D
    rw [eq]
    exact propext (hc _ _ _)
  exact ⟨D,good_iff.mp (e.symm ▸ h),e⟩

theorem guard_iff (t : H) :
    IsTable (tableOf t) ↔ ∃ C : LadderTable, GoodLadder C ∧ table C = tableOf t := by
  refine ⟨IsTable.realize,?_⟩
  rintro ⟨C,hc,eq⟩
  exact eq ▸ good_iff.mpr hc

theorem represent_table (C : LadderTable) :
    ∃ t : H, tableOf t = table C ∧ (IsTable (tableOf t) ↔ GoodLadder C) := by
  obtain ⟨t,ht⟩ := table_onto (table C)
  exact ⟨t,ht,by rw [ht,good_iff]⟩

end
end Moore.Reading.Check
