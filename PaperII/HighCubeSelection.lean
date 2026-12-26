import PaperII.HighPathProf

/-!
# Locally decided injections covering a family of requests

Reserve one infinite row in the large set for each countable ordinal.
The first request for a point outside the reserve inserts that point
at the head of its row and shifts the reserve along the row. Whether
the insertion takes place only tests countably many earlier requests.
-/
namespace PaperII.HighPath.Rain
open Continuum Set Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
open scoped Classical
noncomputable section
variable {P X Y : Type} [Preorder P]

namespace Cube

variable (b : Level × ℕ ↪ X) (d : Level → X)

def insertAt (i : Level) : Prop :=
  d i ∉ range b ∧ ∀ j : Iio i, d j.val ≠ d i

def row (i : Level) (n : ℕ) : X :=
  if insertAt b d i then (if n = 0 then d i else b (i,n-1)) else b (i,n)

theorem row_reserved (i : Level) (n : ℕ) :
    row b d i n = d i ∧ insertAt b d i ∨ ∃ k, row b d i n = b (i,k) := by
  unfold row
  split
  · split
    · exact .inl ⟨rfl,by assumption⟩
    exact .inr ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

theorem rows {i j : Level} {n m : ℕ} (h : row b d i n = row b d j m) : i = j := by
  rcases row_reserved b d i n with ⟨x,p⟩|⟨k,x⟩ <;>
    rcases row_reserved b d j m with ⟨y,q⟩|⟨l,y⟩ <;> rw [x,y] at h
  · exact le_antisymm (le_of_not_gt fun l => p.2 ⟨j,l⟩ h.symm)
      (le_of_not_gt fun l => q.2 ⟨i,l⟩ h)
  · exact (p.1 ⟨_,h.symm⟩).elim
  · exact (q.1 ⟨_,h⟩).elim
  exact congrArg Prod.fst (b.injective h)

def matrix : Level × ℕ ↪ X where
  toFun z := row b d z.1 z.2
  inj' := by
    rintro ⟨i,n⟩ ⟨j,m⟩ h
    change row b d i n = row b d j m at h
    obtain rfl := rows b d h
    by_cases a : insertAt b d i
    · cases n <;> cases m <;> simp only [row,ite_eq_left a,Nat.succ_ne_zero,
        ↓reduceIte,Nat.succ_sub_one] at h
      · rfl
      · exact (a.1 ⟨_,h.symm⟩).elim
      · exact (a.1 ⟨_,h⟩).elim
      exact congrArg (fun z : Level × ℕ => (z.1,z.2+1)) (b.injective h)
    simp only [row,ite_eq_right a] at h
    exact b.injective h

variable {D : Level → Point P → X}

theorem located_insert (l : ∀ i, Located (D i)) (i : Level) :
    Located (fun G => insertAt b (fun z => D z G) i) := by
  have := (initial_countable i).to_subtype
  have k := Located.all (a := fun G (j : Iio i) => D j.val G ≠ D i G)
    (fun j => ((l j.val).pair (l i)).map fun z => z.1 ≠ z.2)
  exact ((l i).pair k).map (fun z => z.1 ∉ range b ∧ z.2)

theorem located_matrix (l : ∀ i, Located (D i)) (z : Level × ℕ) :
    Located (fun G => matrix b (fun i => D i G) z) :=
  ((l z.1).pair (located_insert b l z.1)).map (fun w =>
    if w.2 then (if z.2 = 0 then w.1 else b (z.1,z.2-1)) else b z)

theorem covers (l : ∀ i, Located (D i)) (i : Level) (p : P) :
    ∃ q ≤ p, ∃ z, ∀ᶠ G in generic q, matrix b (fun k => D k G) z = D i G := by
  obtain ⟨q,m,x,h⟩ := l i p
  by_cases v : x ∈ range b
  · obtain ⟨⟨j,n⟩,rfl⟩ := v
    obtain ⟨r,k,v|v⟩ := located_iff.mp (located_insert b l j) q
    · refine ⟨r,k.trans m,(j,n+1),?_⟩
      filter_upwards [v,h.filter_mono (generic_mono k)] with G a e
      change row b _ j (n+1) = _
      simp only [row,ite_eq_left a,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,e]
    refine ⟨r,k.trans m,(j,n),?_⟩
    filter_upwards [v,h.filter_mono (generic_mono k)] with G a e
    change row b _ j n = _
    rw [row,ite_eq_right a,e]
  by_contra k
  have := (segment_countable i).to_subtype
  have miss (j : Iic i) : ∀ᶠ G in generic q, matrix b (fun z => D z G) (j.val,0) ≠ D i G :=
    (((located_matrix b l (j.val,0)).pair (l i)).map fun z => z.1 = z.2).reject
      (fun r a e => k ⟨r,a.trans m,_,e⟩)
  obtain ⟨G,u,w⟩ := (h.and (eventually_countable_forall.mpr miss)).exists
  obtain ⟨j,y,e⟩ := wellFounded_lt.has_min {j | D j G = x} ⟨i,u⟩
  change D j G = x at y
  have fresh : insertAt b (fun z => D z G) j :=
    ⟨by simpa only [y] using v,fun a h => e _ (h.trans y) a.property⟩
  apply w ⟨j,le_of_not_gt (e _ u)⟩
  change row b _ j 0 = _
  rw [row,ite_eq_left fresh,ite_eq_left rfl,y,u]

theorem selection {W : Type} (g : ℵ₁ ≤ #X) (w : #W ≤ ℵ₁)
    (d : W → Point P → X) (l : ∀ i, Located (d i)) :
    ∃ j : Point P → Level ↪ X, (∀ i, Located (fun G => j G i)) ∧
      ∀ i p, ∃ q ≤ p, ∃ a, ∀ᶠ G in generic q, j G a = d i G := by
  have pair : #(Level × ℕ) = ℵ₁ := by
    rw [mk_prod,lift_id,lift_id,level_card,mk_nat]
    exact mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero
  obtain ⟨u⟩ := Cardinal.eq.mp (level_card.trans pair.symm)
  obtain ⟨b⟩ := (le_def _ _).mp (pair.trans_le g)
  obtain ⟨f⟩ := (le_def _ _).mp (w.trans_eq level_card.symm)
  let a : Level → Point P → X := Function.extend f d (fun i _ => b (i,0))
  have h (i) : a (f i) = d i := f.injective.extend_apply ..
  have k (i) : Located (a i) := by
    by_cases v : ∃ z, f z = i
    · obtain ⟨z,rfl⟩ := v
      rw [h]
      exact l _
    rw [show a i = (fun _ => b (i,0)) from Function.extend_apply' _ _ _ v]
    exact fun p => ⟨p,le_rfl,_,Eventually.of_forall fun _ => rfl⟩
  refine ⟨fun G => u.toEmbedding.trans (matrix b (fun z => a z G)),
    fun i => located_matrix b k (u i),?_⟩
  intro i p
  obtain ⟨q,m,z,y⟩ := covers b k (f i) p
  refine ⟨q,m,u.symm z,?_⟩
  change ∀ᶠ G in generic q, matrix b (fun i => a i G) (u (u.symm z)) = d i G
  rwa [u.apply_symm_apply,← h]

end Cube
end
end PaperII.HighPath.Rain
