import Moore.LadderCode
import Moore.Tuple

/-!
One graph in H(ω₂) records the ranks of all six-tuples. Its local
checks are totality, comparison, and no missing predecessors.
-/
namespace Moore.Ranks
noncomputable section
open Moore.Bounded Moore.Syntax Moore.Reading.Check
open Continuum (Mu Index)
open Continuum.FiniteHeight
open Ordinal Cardinal

abbrev Six := Tuple.Six
def atM (i : Mu) := val (Tuple.mu i)

theorem cast_ord {a b : O} (e : a = b) (x : a.ToType) :
    (Equiv.cast (congrArg Ordinal.ToType e) x).toOrd.val = x.toOrd.val := by
  subst b
  rfl

theorem mu_ord (i : Mu) : (Tuple.mu i).toOrd.val = Index.rank i := by
  refine (cast_ord (ord_aleph 1) i).trans ?_
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply le_antisymm
    · by_contra! lt
      let j : Mu := ToType.mk ⟨Index.rank i,lt.trans i.toOrd.property⟩
      have e : j.toOrd.val = Index.rank i := by simp [j,ToType.toOrd]
      have ji : j < i := ToType.mk.symm.lt_iff_lt.mp (e.trans_lt lt)
      exact ji.ne (Index.rank_inj ((ih j ji).symm.trans e))
    · by_contra! lt
      let j := Index.ofOrd i.toOrd.val i.toOrd.property
      have e : Index.rank j = i.toOrd.val := Index.rank_ofOrd _
      have ji : j < i := Index.rank_lt_rank.mp (e.trans_lt lt)
      exact ji.ne (ToType.mk.symm.injective (Subtype.ext ((ih j ji).trans e)))

theorem mu_lt (i j : Mu) : Tuple.mu i < Tuple.mu j ↔ i < j := by
  exact ToType.mk.symm.lt_iff_lt.symm.trans (by
    change (Tuple.mu i).toOrd.val < (Tuple.mu j).toOrd.val ↔ _
    rw [mu_ord,mu_ord]
    exact Index.rank_lt_rank)

theorem atM_lt (i j : Mu) : mem (atM i) (atM j) ↔ i < j := (val_lt _ _).trans (mu_lt i j)
theorem atM_eq (i j : Mu) : atM i = atM j ↔ i = j :=
  (val_inj.comp Tuple.mu.injective).eq_iff

theorem atM_nat (n : ℕ) : atM (Tuple.nat n) = Bounded.Test.num n := by
  apply congrArg val
  apply ToType.mk.symm.injective
  apply Subtype.ext
  change (Tuple.mu _).toOrd.val = (number n).toOrd.val
  rw [mu_ord]
  simp [Tuple.nat,Continuum.Packing.nat,number,ToType.toOrd]

theorem allM (P : H → Prop) : Test.All mu P ↔ ∀ i, P (atM i) :=
  (Test.al _).trans Tuple.mu.surjective.forall

theorem exM (P : H → Prop) : Test.Ex mu P ↔ ∃ i, P (atM i) :=
  (Test.el _).trans Tuple.mu.surjective.exists

def graph (G : H) (x : Six) (i : Mu) : Prop :=
  Has G (atM x.1) [atM x.2.1,atM x.2.2.1,atM x.2.2.2.1,
    atM x.2.2.2.2.1,atM x.2.2.2.2.2,atM i]

def Valid (G : H) : Prop :=
  (∀ x, ∃ i, graph G x i) ∧
  (∀ x y i j, graph G x i → graph G y j → (i < j ↔ Tuple.block.earlier x y)) ∧
  ∀ x i, graph G x i → ∀ j < i, ∃ y, graph G y j

theorem rank_lt (x y : Six) :
    Tuple.block.rank x < Tuple.block.rank y ↔ Tuple.block.earlier x y := by
  rw [← Index.rank_lt_rank,Tuple.block.rank_eq,Tuple.block.rank_eq]
  exact Ordinal.typein_lt_typein _

theorem initial (x : Six) (j : Mu) (h : j < Tuple.block.rank x) :
    ∃ y, Tuple.block.rank y = j := by
  have lt := Index.rank_lt_rank.mpr h
  rw [Tuple.block.rank_eq] at lt
  obtain ⟨y,e⟩ := typein_surj _ (lt.trans (typein_lt_type _ x))
  exact ⟨y,Index.rank_inj ((Tuple.block.rank_eq y).trans e)⟩

theorem unique {G : H} (h : Valid G) (x : Six) (i : Mu) :
    graph G x i ↔ Tuple.block.rank x = i := by
  have eq (x : Six) : ∀ i, graph G x i → Tuple.block.rank x = i := by
    have wf : WellFounded Tuple.block.earlier := Subrelation.wf
      (fun {x y} e => (rank_lt x y).mpr e) (InvImage.wf Tuple.block.rank wellFounded_lt)
    induction x using wf.induction with
    | h x ih =>
      intro i hi
      apply le_antisymm
      · by_contra! lt
        obtain ⟨y,e⟩ := initial x _ lt
        have yx := (rank_lt y x).mp (e.trans_lt lt)
        obtain ⟨j,hj⟩ := h.1 y
        exact ((h.2.1 _ _ _ _ hj hi).mpr yx).ne ((ih y yx j hj).symm.trans e)
      · by_contra! lt
        obtain ⟨y,hy⟩ := h.2.2 _ _ hi _ lt
        have yx := (h.2.1 _ _ _ _ hy hi).mp lt
        exact ((rank_lt y x).mpr yx).ne (ih y yx _ hy)
  refine ⟨eq x i,fun e => ?_⟩
  obtain ⟨j,hj⟩ := h.1 x
  rwa [← e,eq x j hj]

def mr : Moore.Reading.Check.Repr Mu where
  code := atM
  inject := val_inj.comp Tuple.mu.injective
  size := (mk_ord_toType _).trans_le base_one.ge
  test z i := z = atM i
  exact _ _ := Iff.rfl

local infixr:60 " ⊗ᵣ " => Moore.Reading.Check.Repr.prod

theorem exists_graph : ∃ G, Valid G := by
  let R := mr ⊗ᵣ mr ⊗ᵣ mr ⊗ᵣ mr ⊗ᵣ mr ⊗ᵣ mr ⊗ᵣ mr
  obtain ⟨G,g⟩ := R.represent (fun t => Tuple.block.rank (t.1,t.2.1,t.2.2.1,
    t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1) = t.2.2.2.2.2.2)
  have iff' (x : Six) (i : Mu) : graph G x i ↔ Tuple.block.rank x = i := by
    have f := g (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,i)
    rw [mem_repr] at f
    exact f
  refine ⟨G,fun x => ⟨_,(iff' _ _).mpr rfl⟩,?_,?_⟩
  · intro x y i j hx hy
    rw [← (iff' _ _).mp hx,← (iff' _ _).mp hy,rank_lt]
  · intro x i hx j hj
    obtain ⟨y,e⟩ := initial x j (hj.trans_eq ((iff' _ _).mp hx).symm)
    exact ⟨y,(iff' _ _).mpr e⟩

end
end Moore.Ranks
