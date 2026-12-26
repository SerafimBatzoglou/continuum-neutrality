import Neutral.Pred
import Mathlib.Order.Interval.Finset.Nat
/-! A single sparse prescription for all possible ladders and reals
in a countable second model. -/
namespace Neutral.ListStep
open Moore Moore.Reading Set Ordinal
open scoped Classical
noncomputable section

structure Ladder (δ : I) where
  seq : ℕ → I
  inc : StrictMono seq
  low : ∀ n, seq n < δ
  high : ∀ i < δ, ∃ n, i < seq n

variable {δ : I}

def points (C : LadderTable) (g : GoodLadder C) (h : AtLimit δ) : Ladder δ where
  seq := Pred.ladder_seq C δ
  inc := by
    intro i j l
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (Pred.ladder_seq C δ i).toOrd.val < (Pred.ladder_seq C δ j).toOrd.val
    rw [Pred.ladderSeq_ok g h,Pred.ladderSeq_ok g h]
    exact (g _ δ.toOrd.property h).1 l
  low := by
    intro n
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (Pred.ladder_seq C δ n).toOrd.val < δ.toOrd.val
    rw [Pred.ladderSeq_ok g h]
    exact (g _ δ.toOrd.property h).2.1 n
  high := by
    intro i hi
    have l := g _ δ.toOrd.property h
    obtain ⟨n,hn⟩ := l.2.2 i.toOrd.val (Ordinal.ToType.mk.symm.strictMono hi)
    refine ⟨n+1,Ordinal.ToType.mk.symm.lt_iff_lt.mp ?_⟩
    change i.toOrd.val < (Pred.ladder_seq C δ (n+1)).toOrd.val
    rw [Pred.ladderSeq_ok g h]
    exact hn.trans_lt (l.1 (Nat.lt_succ_self _))

def Sparse (δ : I) (D : Set I) : Prop :=
  D ⊆ Iio δ ∧ ∀ i < δ, (D ∩ Iic i).Finite

theorem Ladder.sparse (L : Ladder δ) : Sparse δ (range L.seq) := by
  constructor
  · rintro _ ⟨n,rfl⟩; exact L.low n
  intro i hi
  obtain ⟨m,hm⟩ := L.high i hi
  refine ((finite_Iio m).image L.seq).subset ?_
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact ⟨n,L.inc.lt_iff_lt.mp ((mem_Iic.mp hn).trans_lt hm),rfl⟩

theorem Ladder.tail (L : Ladder δ) {i : I} (hi : i < δ) :
    ∃ m, ∀ n ≥ m, i < L.seq n := by
  obtain ⟨m,h⟩ := L.high i hi
  exact ⟨m,fun _ l => h.trans_le (L.inc.monotone l)⟩

def piece (z : Word) (n : ℕ) : Piece := ⟨n,fun k => z k.val⟩

def listWord (X : ℕ → Word) : Word := fun n => X n.unpair.1 n.unpair.2

theorem listWord_column (X : ℕ → Word) (j : ℕ) : column (listWord X) j = X j := by
  funext k
  simp [column,listWord]

theorem lists (S : Set Word) (h : S.Countable) :
    ∃ z, ∀ x ∈ S, ∃ j, x = column z j := by
  obtain ⟨X,e⟩ := (h.insert (fun _ => false)).exists_eq_range
    ⟨_,mem_insert _ _⟩
  refine ⟨listWord X,?_⟩
  intro x hx
  have t : x ∈ range X := e ▸ (show x ∈ insert (fun _ => false) S from .inr hx)
  obtain ⟨j,rfl⟩ := t
  exact ⟨j,(listWord_column X j).symm⟩

def thin (base : Ladder δ) (η : I) (L : ℕ → Ladder δ) : Set I :=
  {i | η ≤ i ∧ ∃ j, base.seq j ≤ i ∧ i ∈ range (L j).seq}

theorem thin_sparse (base : Ladder δ) (η : I) (L : ℕ → Ladder δ) :
    Sparse δ (thin base η L) := by
  constructor
  · rintro _ ⟨_,j,_,n,rfl⟩
    exact (L j).low n
  intro i hi
  obtain ⟨m,hm⟩ := base.high i hi
  refine ((finite_Iio m).biUnion (fun j _ => (L j).sparse.2 i hi)).subset ?_
  rintro x ⟨⟨_,j,hj,hx⟩,l⟩
  have b : j < m := base.inc.lt_iff_lt.mp ((hj.trans (mem_Iic.mp l)).trans_lt hm)
  exact mem_biUnion b ⟨hx,l⟩

def width (base : Ladder δ) (i : I) : ℕ :=
  if h : i < δ then Nat.find (base.high i h) else 0

theorem width_large (base : Ladder δ) {i : I} (hi : i < δ) {k : ℕ} (h : base.seq k ≤ i) :
    k < width base i := by
  rw [width,dite_eq_left hi]
  exact base.inc.lt_iff_lt.mp (h.trans_lt (Nat.find_spec (base.high i hi)))

theorem thin_writes (base : Ladder δ) {η : I} (he : η < δ) (L : ℕ → Ladder δ)
    (z : Word) (f : Writer) (agree : ∀ i ∈ thin base η L, f i = piece z (width base i)) (j : ℕ) :
    Writes (f ∘ (L j).seq) z := by
  obtain ⟨m,hm⟩ := (L j).tail (max_lt he (base.low j))
  have eq (n) (h : n ≥ m) :
      (f ∘ (L j).seq) n = piece z (width base ((L j).seq n)) := by
    obtain ⟨a,b⟩ := max_lt_iff.mp (hm n h)
    exact agree _ ⟨a.le,j,b.le,n,rfl⟩
  constructor
  · refine ⟨m,fun n hn => ?_⟩
    rw [eq n hn]; exact fun _ => rfl
  intro k
  obtain ⟨r,hr⟩ := (L j).tail (base.low k)
  refine ⟨max m r,fun n hn => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  rw [eq n x]
  exact width_large base ((L j).low n) (hr n y).le

theorem simultaneous (base : Ladder δ) {η : I} (he : η < δ)
    (A : Set (Ladder δ)) (ha : A.Countable) (S : Set Word) (hs : S.Countable) :
    ∃ (D : Set I) (w : Writer) (z : Word), Sparse δ D ∧ (∀ i ∈ D, η ≤ i) ∧
      (∀ x ∈ S, ∃ j, x = column z j) ∧
      ∀ f : Writer, (∀ i ∈ D, f i = w i) → ∀ L ∈ A, Writes (f ∘ L.seq) z := by
  obtain ⟨z,hz⟩ := lists S hs
  obtain ⟨L,e⟩ := (ha.insert base).exists_eq_range ⟨base,mem_insert _ _⟩
  refine ⟨thin base η L,fun i => piece z (width base i),z,thin_sparse _ _ _,
    fun _ h => h.1,hz,?_⟩
  intro f hf K hK
  have m : K ∈ range L := e ▸ (show K ∈ insert base A from .inr hK)
  obtain ⟨j,rfl⟩ := m
  exact thin_writes base he L z f hf j

end
end Neutral.ListStep
