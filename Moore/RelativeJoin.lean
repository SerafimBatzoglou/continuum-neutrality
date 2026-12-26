import Moore.RelativeRaw

namespace Moore.Relative
open Set Branches Mixed Mixed.Block
open Continuum (Compatible Cohen)
open scoped Classical
noncomputable section

variable {P V Idx : Type} [Preorder P] {T : Template} {D : Plan T Idx} {r : Finset (Idx × ℕ)}
  {a b : Raw Idx V} {vote : Idx × ℕ → Bool → Prop}

theorem branch_in {x} (h : x ∈ a.branch) : x.1 ∈ sites a :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem color_in {x} (h : x ∈ a.color) : x.1.1 ∈ sites a :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => x.1.1) h)

theorem extension {z : PositiveRoot D r} {c : Color (NegativeRoot D r)}
    (ha : Check D.path vote a) (h : Captures D r z c a)
    (u : PositiveRoot D r) (le : u ≤ z) (t : Raw Idx V)
    (extra : ∀ x ∈ a.branch, x.1 ∉ r → x ∈ t.branch)
    (root : ∀ k : r, node D k (u k).val ∈ t.branch)
    (colors : a.color ⊆ t.color) (bits : t.bits ≤ a.bits) :
    value D.path t ≤ value D.path a := by
  refine ⟨?_,colors,bits⟩
  rintro _ ⟨m,y,hy,e⟩
  by_cases f : y.1 ∈ r
  · let k : r := ⟨y.1,f⟩
    have step : Before D.path y (node D k (u k).val) := by
      have eq := h.branch y hy k rfl
      exact eq.symm ▸ (before_node D (k := k.val) _ _).mpr (le k)
    exact ⟨m,_,root k,before_trans D.sides m (ha.branch _ hy).1 (u k).val.property e step⟩
  exact ⟨m,y,extra _ hy f,e⟩

theorem merge {z w : PositiveRoot D r} {c d : Color (NegativeRoot D r)}
    (ha : Check D.path vote a) (hb : Check D.path vote b)
    (pa : Captures D r z c a) (pb : Captures D r w d b)
    (same : ∀ k ∈ r, vote k (bit D k))
    (dis : sites a ∩ sites b ⊆ r)
    (nodes : Compatible z w) (colors : Compatible c d) (bits : Compatible a.bits b.bits) :
    ∃ t : Raw Idx V, Check D.path vote t ∧
      value D.path t ≤ value D.path a ∧ value D.path t ≤ value D.path b := by
  obtain ⟨u,ua,ub⟩ := nodes
  obtain ⟨f,fa,fb⟩ := colors
  obtain ⟨e,ea,eb⟩ := bits
  let M := (a.branch ∪ b.branch).filter (fun x => x.1 ∉ r)
  let N := r.attach.image (fun k : r => node D k (u k).val)
  let t : Raw Idx V := ⟨M ∪ N,a.color ∪ b.color,e⟩
  have root (k : r) : node D k (u k).val ∈ t.branch :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun k : r => node D k (u k).val) (Finset.mem_attach r k))
  have across (x) (hx : x ∈ a.color) (y) (hy : y ∈ b.color) :
      ¬ Conflict D.path x y := by
    intro bad
    have eq : x.1.1 = y.1.1 := by
      rcases bad with ⟨h,_⟩|⟨_,_,h|h⟩
      · exact congrArg Prod.fst h
      · exact h.1
      exact h.1.symm
    have m := dis (Finset.mem_inter.mpr ⟨color_in hx,eq.symm ▸ color_in hy⟩)
    obtain ⟨x',xm,ex⟩ := pa.color x hx m
    obtain ⟨y',ym,ey⟩ := pb.color y hy (eq ▸ m)
    exact f.ok.2 _ (fa xm) _ (fb ym)
      ((dye_clash D r _ _).mp (by rwa [ex,ey]))
  refine ⟨t,?_,extension ha pa u ua t (fun x h n => Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h,n⟩)) root Finset.subset_union_left ea,
    extension hb pb u ub t (fun x h n => Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h,n⟩)) root Finset.subset_union_right eb⟩
  constructor
  · intro x hx
    rcases Finset.mem_union.mp hx with m|n
    · exact (Finset.mem_union.mp (Finset.mem_filter.mp m).1).elim (ha.branch _) (hb.branch _)
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp n
    exact ⟨(u k).val.property,same k k.property⟩
  · intro x hx y hy eq
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with m|m
    · obtain ⟨h,n⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp h with h|h <;>
        rcases Finset.mem_union.mp (Finset.mem_filter.mp m).1 with m|m
      · exact ha.unique _ h _ m eq
      · exact (n (dis (Finset.mem_inter.mpr ⟨branch_in h,eq.symm ▸ branch_in m⟩))).elim
      · exact (n (dis (Finset.mem_inter.mpr ⟨eq.symm ▸ branch_in m,branch_in h⟩))).elim
      exact hb.unique _ h _ m eq
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp m
      exact ((Finset.mem_filter.mp h).2 (eq.symm ▸ k.property)).elim
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact ((Finset.mem_filter.mp m).2 (eq ▸ k.property)).elim
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    obtain rfl : i = j := Subtype.ext eq
    rfl
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (ha.color _) (hb.color _)
  intro x hx y hy
  rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with m|m
  · exact ha.safe _ h _ m
  · exact across x h y m
  · intro bad
    apply across y m x h
    rcases bad with ⟨l,n⟩|⟨l,e,d⟩
    · exact Or.inl ⟨l.symm,n.symm⟩
    exact Or.inr ⟨l.symm,e.symm,d.symm⟩
  exact hb.safe _ h _ m

end
end Moore.Relative
