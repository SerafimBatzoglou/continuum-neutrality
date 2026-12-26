import Moore.GroundPrepPoset

/-!
# Diamond from a single column of the preparation

At every countable ordinal δ a value of μ codes an arbitrary subset
of δ by CH. Build a descending sequence deciding longer initial segments
of the target while forcing points into a named club. At the supremum
of these points, one coordinate is still free in the exact union.
-/

namespace Moore.Iteration.Ground.Add

open Cardinal Set Continuum
open Continuum.StationaryName (Name ClubAt)
open Continuum.Value (some_at)
open scoped Classical
noncomputable section

variable {V : Type}
abbrev Rows (V : Type) := A (V × Mu)

def Diamond (P : Type) [Preorder P] : Prop :=
  ∃ D : Mu → Mu → Value P,
    (∀ i j p, (D i j).atCond p → j < i) ∧
    ∀ (f c : Name ℵ₁ P) p, ClubAt c p →
      ∃ q ≤ p, ∃ i, (c i).atCond q ∧
        ∀ j < i, ∀ r ≤ q, (D i j).atCond r ↔ (f j).atCond r

theorem decoder (ch : (2 ^ ℵ₀ : K) = ℵ₁) :
    ∃ d : ∀ i : Mu, Mu → Set (Iio i), ∀ i, Function.Surjective (d i) := by
  have ex (i : Mu) : ∃ d : Mu → Set (Iio i), Function.Surjective d := by
    have le : #(Set (Iio i)) ≤ #Mu := by
      rw [mk_set,mk_ord_toType]
      exact (power_le_power_left two_ne_zero (mk_le_aleph0_iff.mpr (mu_initial i))).trans_eq ch
    obtain ⟨e⟩ := (le_def _ _).mp le
    exact ⟨Function.invFun e,fun x => ⟨e x,Function.leftInverse_invFun e.injective x⟩⟩
  exact Classical.axiomOfChoice ex

theorem limit_points (f : ℕ → Mu) (inc : ∀ n, f n < f (n+1)) :
    ∃ i : Mu, (∀ n, f n < i) ∧ ∀ j < i, ∃ n, j < f n := by
  have reg : RegularHeight ℵ₁ := ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
  have h : {i : Mu | ∀ n, f n < i}.Nonempty :=
    reg.strict_bound (mk_nat.trans_lt aleph0_lt_aleph_one) f
  obtain ⟨i,hi,min⟩ := wellFounded_lt.has_min _ h
  refine ⟨i,hi,?_⟩
  intro j lt
  by_contra! no
  exact min j (fun n => (inc n).trans_le (no (n+1))) lt

variable {f c : Name ℵ₁ (Rows V)} {p : Rows V}

abbrev State (p : Rows V) := (Iic p) × Mu

structure Advance (f c : Name ℵ₁ (Rows V)) (x y : State p) : Prop where
  down : y.1.val ≤ x.1.val
  lt : x.2 < y.2
  dom : ∀ a ∈ x.1.val.dom, a.2 < y.2
  club : (c y.2).atCond y.1.val
  decide : ∀ j < y.2, ∀ r ≤ y.1.val, (f j).atCond r ↔ (f j).atCond y.1.val

theorem advance (f : Name ℵ₁ (Rows V)) (hc : ClubAt c p) (x : State p) :
    ∃ y : State p, Advance f c x y := by
  have reg : RegularHeight ℵ₁ := ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
  obtain ⟨v,hv⟩ := x.1.val.bounded
  obtain ⟨u,hu⟩ := reg.strict_bound (mk_nat.trans_lt aleph0_lt_aleph_one) (fun _ => x.2)
  obtain ⟨q,l,j,m⟩ := (some_at ..).mp (hc.1 (max u v)) x.1.val x.1.property
  have sm : #(Iio j.val) < ℵ₁ := lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr (mu_initial _))
  obtain ⟨r,rq,s,eq⟩ := Preparation.decide_subset reg A.shortClosed sm
    (fun t : Iio j.val => f t.val) q
  exact ⟨(⟨r,(rq.trans l).trans x.1.property⟩,j.val),rq.trans l,
    (hu 0).trans_le ((le_max_left ..).trans j.property),
    fun a ha => (hv a ha).trans_le ((le_max_right ..).trans j.property),
    Value.down _ rq m,fun a ha t ht => (eq ⟨a,ha⟩ t ht).trans (eq ⟨a,ha⟩ r le_rfl).symm⟩

theorem fresh_guess (f : Name ℵ₁ (Rows V)) (hc : ClubAt c p) :
    ∃ q ≤ p, ∃ i, (c i).atCond q ∧ (∀ v : V, (v,i) ∉ q.dom) ∧
      ∀ j < i, ∀ r ≤ q, (f j).atCond r ↔ (f j).atCond q := by
  choose next hn using advance f hc
  let s : ℕ → State p := fun n => next^[n] (⟨p,mem_Iic.mpr le_rfl⟩,Classical.choice mu_nonempty)
  have step (n) : Advance f c (s n) (s (n+1)) := by
    unfold s
    rw [Function.iterate_succ_apply']
    exact hn _
  let seq := fun n => (s n).1.val
  let pt := fun n => (s n).2
  have desc : Antitone seq := antitone_nat_of_succ_le (fun n => (step n).down)
  obtain ⟨i,lt,cof⟩ := limit_points pt (fun n => (step n).lt)
  obtain ⟨q,le,dom⟩ := A.amalgamate seq (fun m n =>
    ⟨seq (max m n),desc (le_max_left ..),desc (le_max_right ..)⟩)
  have qp : q ≤ p := (le 0).trans (s 0).1.property
  have mem (n) : (c (pt (n+1))).atCond q := Value.down _ (le _) (step n).club
  refine ⟨q,qp,i,hc.2 q qp i ?_ ?_,?_,?_⟩
  · exact (some_at ..).mpr fun r l => ⟨r,le_rfl,⟨pt 1,lt _⟩,Value.down _ l (mem 0)⟩
  · intro j hj
    obtain ⟨n,jn⟩ := cof j hj
    exact (some_at ..).mpr fun r l =>
      ⟨r,le_rfl,⟨pt (n+1),jn.trans (step n).lt,lt _⟩,Value.down _ l (mem n)⟩
  · intro v m
    obtain ⟨n,h⟩ := mem_iUnion.mp (dom.le m)
    exact (lt_irrefl i) (((step n).dom (v,i) h).trans (lt _))
  intro j hj r l
  obtain ⟨n,jn⟩ := cof j hj
  have eq := (step n).decide j (jn.trans (step n).lt)
  exact (eq r (l.trans (le _))).trans (eq q (le _)).symm

theorem diamond (v : V) (ch : (2 ^ ℵ₀ : K) = ℵ₁) : Diamond (Rows V) := by
  obtain ⟨d,onto⟩ := decoder ch
  let test (i j : Mu) (x : Mu) : Prop := ∃ h : j < i, (⟨j,h⟩ : Iio i) ∈ d i x
  refine ⟨fun i j => cell (v,i) (test i j),?_,?_⟩
  · intro i j r hr
    obtain ⟨_,_,_,⟨_,h,_⟩,_⟩ := hr r le_rfl
    exact h
  intro f c p hc
  obtain ⟨q,qp,i,ci,fresh,eq⟩ := fresh_guess f hc
  obtain ⟨a,ha⟩ := onto i {j | (f j.val).atCond q}
  obtain ⟨r,rq,dom,e⟩ := put q (v,i) (fresh v) a
  have hit : (v,i) ∈ r.dom := dom.symm ▸ mem_insert _ _
  refine ⟨r,rq.trans qp,i,Value.down _ rq ci,?_⟩
  intro j hj u l
  rw [cell_at (l.1 hit),l.2 _ hit,e,eq j hj u (l.trans rq)]
  unfold test
  rw [ha]
  exact ⟨fun h => h.choose_spec,fun m => ⟨hj,m⟩⟩

end
end Moore.Iteration.Ground.Add

