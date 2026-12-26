import Moore.SmallCentered

/-!
# Preservation of the negative weak Kurepa hypothesis

For each forced path choose a directed piece with cofinally many
normalized decisions. Within a fixed piece, distinct forced paths
have distinct traces, each belonging to the limits of one small
family of ground sets. A single tree of restrictions bounds all such
traces for that piece.
-/

namespace Moore.PhiTree
open Moore.Branches Set Cardinal
open Continuum (CCC)
noncomputable section
variable {P : Type} [Preorder P]

namespace DirectedCover

theorem ccc (h : DirectedCover P) : CCC P := by
  obtain ⟨G,dir,all⟩ := h
  intro t anti
  have sub (n : ℕ) : (t ∩ G n).Subsingleton := by
    intro p mp q mq
    by_contra ne
    obtain ⟨r,_,rp,rq⟩ := dir n _ mp.2 _ mq.2
    exact anti mp.1 mq.1 ne ⟨r,rp,rq⟩
  apply (countable_iUnion (fun n => (sub n).countable)).mono
  intro p mp
  obtain ⟨n,m⟩ := all p
  exact mem_iUnion.mpr ⟨n,mp,m⟩

theorem bound (cover : DirectedCover P) (ground : NoWeakKurepa)
    {T : Input P} (law : TreeLaw T) {b : P} {F : Set (Decision P)}
    (paths : ∀ D ∈ F, Path T b D) (diff : F.Pairwise (Different b)) : #F ≤ ℵ₁ := by
  have cc := cover.ccc
  obtain ⟨G,dir,all⟩ := cover
  choose n high using fun x : F => some_cofinal all (paths _ x.property)
  let U := fun k => range (past T (G k))
  let V := fun k => Restrictions.limits Prod.fst (U k)
  have sm (k) : #(V k) ≤ ℵ₁ :=
    Restrictions.bound _ _ ground (mk_range_le.trans nodes_small)
  have mem (x : F) : trace (G (n x)) b x.val ∈ V (n x) := by
    intro i
    obtain ⟨y,my,le⟩ := high x i
    exact ⟨_,mem_range_self y,restriction (dir _) (paths _ x.property) law my le⟩
  let f : F → (Σ k : ℕ, ↥(V k)) := fun x => ⟨n x,_,mem x⟩
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨same,tr⟩ := Sigma.mk.inj eq
    have ee : trace (G (n x)) b x.val = trace (G (n y)) b y.val :=
      congrArg (fun u : Σ k : ℕ, ↥(V k) => u.2.val) eq
    change n x = n y at same
    rw [← same] at ee
    by_contra ne
    exact distinct (dir _) (paths _ x.property) (paths _ y.property) law cc
      (diff x.property y.property (fun h => ne (Subtype.ext h))) (high x) ee
  apply (mk_le_of_injective inj).trans
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => ℵ₁) sm).trans
  rw [sum_const,lift_id,lift_id,mk_nat]
  exact (mul_le_mul' aleph0_lt_aleph_one.le (le_refl _)).trans_eq
    (mul_eq_self aleph0_lt_aleph_one.le)

end DirectedCover

theorem Martin.noSmall (ma : Martin) (ground : NoWeakKurepa) : NoSmallWeakKurepa :=
  fun _ _ size cc _ law _ _ paths diff => (ma.cover cc size).bound ground law paths diff

end
end Moore.PhiTree
