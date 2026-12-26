import Neutral.Fusion
/-! Countable tower induction. Elementary reflection is isolated in a
statement about existence of witnesses for earlier tower segments. -/
namespace Neutral.ListStep
open Moore Moore.Reading Set Ordinal
open scoped Classical
noncomputable section

variable {C : LadderTable} {g : GoodLadder C} {X : Stream} {δ : I}
variable {p : Condition g X} {D F : Set I} {w : Writer}

theorem finite_tail (L : Ladder δ) (a : F.Finite) :
    ∃ m, ∀ n ≥ m, L.seq n ∉ F := by
  obtain ⟨b,hb⟩ := (a.preimage L.inc.injective.injOn).bddAbove
  exact ⟨b+1,fun _ l t => (Nat.not_le_of_gt l) (hb t)⟩

theorem final_prescription (h : AtLimit δ) (hp : p.top < δ) (fin : F.Finite)
    (ok : Respects F w p) :
    ∃ (D : Set I) (v : Writer), Sparse δ D ∧ Respects D v p ∧
      ∀ f : Writer, (∀ i ∈ D, f i = v i) →
        (∀ i ∈ F, i < δ → f i = w i) ∧ Success (points C g h) f (X δ) := by
  let L := points C g h
  let z := listWord (fun _ => X δ)
  let D := (F ∩ Iio δ) ∪ (range L.seq ∩ Ici p.top)
  let v : Writer := fun i => if i ∈ F then w i else piece z (width L i)
  have sp : Sparse δ D := by
    refine ⟨union_subset inter_subset_right (inter_subset_left.trans L.sparse.1),?_⟩
    intro i hi
    exact ((fin.union (L.sparse.2 i hi))).subset fun _ m =>
      m.1.elim (fun l => Or.inl l.1) (fun r => Or.inr ⟨r.1,m.2⟩)
  have r : Respects D v p := by
    intro i hi l
    have a := hi.elim (fun a => a.1) (fun b => (l.not_ge b.2).elim)
    simp [v,a,ok i a l]
  refine ⟨D,v,sp,r,?_⟩
  intro f hf
  refine ⟨fun i a l => (hf i (.inl ⟨a,l⟩)).trans (ite_eq_left a),z,?_,0,
    (listWord_column (fun _ => X δ) 0).symm⟩
  obtain ⟨m,hm⟩ := finite_tail L fin
  obtain ⟨n,hn⟩ := L.tail hp
  have same (k) (hk : max m n ≤ k) : (f ∘ L.seq) k = piece z (width L (L.seq k)) :=
    (hf _ (.inr ⟨⟨k,rfl⟩,(hn k (max_le_iff.mp hk).2).le⟩)).trans
      (ite_eq_right (hm k (max_le_iff.mp hk).1))
  change Writes (f ∘ L.seq) z
  constructor
  · refine ⟨max m n,fun k hk => ?_⟩
    rw [same _ hk]; exact fun _ => rfl
  intro k
  refine ⟨max (max m n) k,fun j hj => ?_⟩
  rw [same j (max_le_iff.mp hj).1]
  exact width_large L (L.low j) (L.inc.monotone (max_le_iff.mp hj).2)

theorem single (M : Model g X δ) (h : AtLimit δ) (hp : p ∈ M.mem) (fin : F.Finite)
    (ok : Respects F w p) :
    ∃ q ≤ p, q.top = δ ∧ Respects F w q ∧ Meets M q.words := by
  have low := M.small h hp
  obtain ⟨D,v,sp,r,k⟩ := final_prescription h low fin ok
  obtain ⟨f,b,m,s,t⟩ := fusion (points C g h) sp hp r
  have valid : Valid g X δ f := by
    intro γ l a
    rcases l.eq_or_lt with rfl|u
    · exact (k f s).2
    exact t _ u a
  exact ⟨⟨δ,f,valid⟩,⟨low.le,b⟩,rfl,(k f s).1,m⟩

theorem Meets.extend {M : Model g X δ} {f : Writer} (m : Meets M p.words)
    (l : δ ≤ p.top) (b : Below p f) : Meets M f := by
  intro n
  obtain ⟨q,mq,e,lt,k⟩ := m n
  exact ⟨q,mq,e,lt,fun i h => (b i ((h.trans lt).trans_le l)).trans (k i h)⟩

structure Tower (g : GoodLadder C) (X : Stream) (α : I) where
  ht : I → I
  atLevel : ∀ i, Model g X (ht i)
  lim : ∀ i ≤ α, AtLimit (ht i)
  inc : StrictMonoOn ht (Iic α)
  cont : ∀ i ≤ α, Reading.Limit i → ∀ x < ht i, ∃ j < i, x < ht j

namespace Tower
variable {α : I} (T : Tower g X α)

def Segment (i j : I) (p : Condition g X) (F : Set I) (w : Writer) (q : Condition g X) :=
  q ≤ p ∧ q.top = T.ht j ∧ Respects F w q ∧
    ∀ k, i ≤ k → k ≤ j → Meets (T.atLevel k) q.words

/-- Elementarity for a fixed finite prescription over an earlier tower.
The implication uses a witness in V before concluding it has one in M. -/
def Reflects : Prop :=
  ∀ i j k, i ≤ j → j < k → k ≤ α → ∀ p ∈ (T.atLevel i).mem,
    ∀ (F : Set I), F.Finite → (∀ x ∈ F, x < T.ht j) → ∀ w,
    (∃ q, T.Segment i j p F w q) →
      ∃ q ∈ (T.atLevel k).mem, T.Segment i j p F w q

def Solves (j : I) : Prop :=
  ∀ i ≤ j, ∀ p ∈ (T.atLevel i).mem, ∀ (F : Set I), F.Finite →
    ∀ w, Respects F w p → ∃ q, T.Segment i j p F w q

theorem mono {i j : I} (a : i ≤ j) (b : j ≤ α) : T.ht i ≤ T.ht j :=
  T.inc.monotoneOn (a.trans b) b a

theorem internal (ref : T.Reflects) {i j k : I} (s : T.Solves j) (u : i ≤ j) (l : j < k)
    (b : k ≤ α) (m : p ∈ (T.atLevel i).mem) (fin : (D ∩ Iio (T.ht j)).Finite)
    (r : Respects D w p) : ∃ q ∈ (T.atLevel k).mem, T.Segment i j p D w q := by
  let A := D ∩ Iio (T.ht j)
  obtain ⟨q,mq,a,e,f,h⟩ := ref i j k u l b p m A fin (fun _ z => z.2) w
    (s i u p m A fin w (fun _ z => r _ z.1))
  exact ⟨q,mq,a,e,fun x z y => f x ⟨z,y.trans_eq e⟩ y,h⟩

end Tower
end
end Neutral.ListStep
