import Moore.PhiColor

/-!
# The first forcing construction at the level of Boolean names

The hypothesis `SmallForcingBound` is the only external preservation
input. The conclusion constructs an actual set-sized ccc poset, proves
density of distinguishing bits for λ many Boolean reals, counts all
Boolean real names, and gives decision data for a branch list and
specialization for every Boolean tree name.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS Moore.Fiber
open Set Cardinal
open Continuum (Value CCC Index)

variable {I : Type} [LinearOrder I] {D : Plan I Label} {i : I}

theorem cohen_consistency (h : D.terms i = (cohen i).terms)
    {p : Full D} {x y : Label} (u : (i,x) ∈ p.graph) (v : (i,y) ∈ p.graph) : Coexist x y := by
  obtain ⟨t,m,_⟩ := p.valid i x y u v
  rw [h] at m
  exact m.2

theorem cohen_insert (h : D.terms i = (cohen i).terms)
    (p : Full D) (n m : ℕ) (lt : m < 2) (fresh : ∀ k, (i,digit n,k) ∉ p.graph) :
    ∃ q ≤ p, (i,digit n,m) ∈ q.graph ∧ q.graph ⊆ insert (i,digit n,m) p.graph := by
  let x : Label := (digit n,m)
  have bit : Bit x := ⟨mem_range_self _,lt⟩
  have allow (y : Label) (t : Bit y) (k : x.1 = y.1 → x.2 = y.2) :
      Allow D (Iio i) i (proj D i p) x y := by
    unfold Allow Grants
    rw [h]
    exact ⟨⟨∅,⟨rfl,bit,t,k⟩,empty_subset _⟩,
      ∅,⟨rfl,t,bit,fun e => (k e.symm).symm⟩,empty_subset _⟩
  have cross (y : Label) (m : (i,y) ∈ p.graph) : Allow D (Iio i) i (proj D i p) x y := by
    apply allow y (cohen_consistency h m m).1
    intro e
    change digit n = y.1 at e
    exact (fresh y.2 (by rw [e]; exact m)).elim
  obtain ⟨q,u,v,sub⟩ := insert_entry p x (proj D i p) le_rfl (allow x bit (fun _ => rfl)) cross
  exact ⟨q,u,v,fun z hz => (sub hz).imp_right (fun l => l.elim id (fun w => w.1))⟩

def real (D : Plan I Label) (i : I) (n : ℕ) : Value (Full D) :=
  Value.close fun p => (i,digit n,1) ∈ p.graph

theorem different {j : I} (hi : D.terms i = (cohen i).terms)
    (hj : D.terms j = (cohen j).terms) (ne : i ≠ j) (p : Full D) :
    ∃ q ≤ p, ∃ n, (real D i n).atCond q ∧ ∀ r ≤ q, ¬(real D j n).atCond r := by
  have fin : (digit ⁻¹' ((fun z => z.2.1) '' p.graph)).Finite :=
    (p.fin.image _).preimage digit.injective.injOn
  obtain ⟨n,fresh⟩ := fin.exists_notMem
  obtain ⟨s,u,m,sub⟩ := cohen_insert hi p n 1 (by decide)
    (fun k h => fresh ⟨(i,digit n,k),h,rfl⟩)
  have absent (k) : (j,digit n,k) ∉ s.graph := by
    intro h
    rcases sub h with e|e
    · exact ne (congrArg Prod.fst e.symm)
    · exact fresh ⟨(j,digit n,k),e,rfl⟩
  obtain ⟨q,v,l,_⟩ := cohen_insert hj s n 0 (by decide) absent
  refine ⟨q,v.trans u,n,fun r h => ⟨_,le_rfl,h (v m)⟩,?_⟩
  intro r hr t
  obtain ⟨w,hw,y⟩ := t r le_rfl
  have e : (0 : ℕ) = 1 := (cohen_consistency hj (hw (hr l)) y).2.2 rfl
  exact Nat.zero_ne_one e

variable {τ : Cardinal.{0}}

/-- A direct name-level statement of the conclusions. The two cardinal
bounds refer to the size of the actual order and all Boolean real names.
The separation property is dense below every condition. -/
structure Result (τ : Cardinal.{0}) (D : Plan (Index τ) Label) : Prop where
  ccc : CCC (Full D)
  size : #(Full D) ≤ τ
  names : #(ℕ → Value (Full D)) ≤ τ
  reals : ∃ r : Index τ → ℕ → Value (Full D), ∀ i j, i ≠ j → ∀ p, ∃ q ≤ p, ∃ n,
    (r i n).atCond q ∧ ∀ s ≤ q, ¬(r j n).atCond s
  phi : ∀ T : Input (Full D), TreeLaw T → CertificateName T

theorem construct (small : SmallForcingBound) (reg : τ.IsRegular) (lt : ℵ₁ < τ)
    (pow : τ ^ ℵ₁ = τ) : ∃ D : Plan (Index τ) Label, Result τ D := by
  classical
  have inf := aleph0_lt_aleph_one.le.trans lt.le
  obtain ⟨book,rep,many⟩ := schedule lt.le pow (labels_small.trans lt.le) (fields_small.trans lt.le)
  obtain ⟨D,_,success⟩ := run small book
  have steps : ∀ i ∈ (univ : Set (Index τ)), LocalStep D (univ ∩ Iio i) i := by
    intro i _
    rw [univ_inter]
    exact (success i).1
  have all := local_quotient_powers (closed_empty D) (closed_univ D) (empty_subset _) steps
  have cc := all.ccc
  have size : #(univ : Set (Index τ)) ≤ τ := by rw [mk_univ,mk_ord_toType]
  refine ⟨D,cc,cond_size inf size (labels_small.trans lt.le),
    names_bound lt.le pow (mk_ord_toType _).le (labels_small.trans lt.le)
      (mk_nat.le.trans aleph0_lt_aleph_one.le) cc,?_,?_⟩
  · obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType _).le.trans many)
    have h (i) := (success (e i)).2.1 (e i).property
    exact ⟨fun i => real D (e i), fun i j ne =>
      different (h i) (h j) (fun eq => e.injective.ne ne (Subtype.ext eq))⟩
  · intro T h
    have positive : Nonempty (Index τ) := by
      rw [← Cardinal.mk_ne_zero_iff,mk_ord_toType]
      exact (aleph0_pos.trans_le inf).ne'
    obtain ⟨a⟩ := positive
    obtain ⟨i,_,w,job,_,eq⟩ := all_names reg lt fields_small rep cc T a
    have f : Factors T (readWord D (Iio i) w) (proj D i) := ⟨proj_ok D i,eq⟩
    have tree := f.tree (proj_onto D i) h
    obtain ⟨L,list,g⟩ := (success i).2.2 w job tree
    have a := closed_below D i
    have sq := (local_quotient_powers a (closed_univ D) (subset_univ _) steps).square a
    exact certificate g f list sq

end Moore.PhiTree
