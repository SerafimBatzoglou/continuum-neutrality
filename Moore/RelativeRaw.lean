import Moore.RelativeProduct

/-!
The common root may use a fixed choice of sides. Outside the root all
finite graphs in two jointly possible labels use disjoint coordinates.
-/
namespace Moore.Relative
open Set Branches Mixed Mixed.Block
open Continuum (Compatible Cohen)
open scoped Classical
noncomputable section

variable {Q P V Idx : Type} [Preorder Q] [Preorder P] {T : Template}

variable (D : Plan T Idx) (r : Finset (Idx × ℕ))

abbrev Inverse := Σ k : r, Minus D k.val

def embed (x : Inverse D r) : Σ k, Minus D k := ⟨x.1.val,x.2⟩

theorem embed_injective : Function.Injective (embed D r) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  obtain rfl := Subtype.ext (congrArg Sigma.fst e : x.val = y.val)
  exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj e).2)

theorem embed_rel (x y : Inverse D r) :
    (Forest.sum (neg D)).rel (embed D r x) (embed D r y) ↔
    (NegativeRoot D r).rel x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases e : i = j
  · subst j
    simp [NegativeRoot,Forest.sum,embed]
  exact iff_of_false (fun a => e (Subtype.ext a.choose)) (fun a => e a.choose)

def dye (x : Inverse D r × ℕ) : Entry Idx := paint D (embed D r x.1,x.2)

theorem dye_clash (x y : Inverse D r × ℕ) :
    Conflict D.path (dye D r x) (dye D r y) ↔ Wide.Clash (NegativeRoot D r) x y := by
  simp only [dye,conflict_paint,Wide.Clash,ne_eq,(embed_injective D r).eq_iff,embed_rel]

structure Captures (z : PositiveRoot D r) (c : Color (NegativeRoot D r)) (a : Raw Idx V) : Prop where
  branch : ∀ x ∈ a.branch, ∀ k : r, x.1 = k.val → x = node D k (z k).val
  color : ∀ x ∈ a.color, x.1.1 ∈ r → ∃ y ∈ c.val, dye D r y = x

variable {D r}
theorem capture {a : Raw Idx V} {vote} (ok : Check D.path vote a)
    (roots : Roots D) (same : ∀ k ∈ r, ∀ d, vote k d → d = bit D k) :
    ∃ z c, Captures D r z c a := by
  have ex (k : r) : ∃ z : Node (pos D k), ∀ x ∈ a.branch, x.1 = k.val →
      x = node D k z.val := by
    by_cases h : ∃ x ∈ a.branch, x.1 = k.val
    · obtain ⟨⟨i,d,e⟩,m,eq⟩ := h
      change i = k.val at eq
      subst i
      have be : d = bit D k := same _ k.property _ (ok.branch _ m).2
      subst d
      exact ⟨⟨⟨e,(ok.branch _ m).1⟩⟩,fun _ h e => ok.unique _ h _ m e⟩
    exact ⟨⟨Classical.choice (roots k)⟩,fun x h' e => (h ⟨x,h',e⟩).elim⟩
  choose z hz using ex
  let F := a.color.filter (fun x => x.1.1 ∈ r)
  have ex' (x : F) : ∃ y, dye D r y = x.val := by
    obtain ⟨⟨⟨k,d,u⟩,n⟩,m⟩ := x
    obtain ⟨m,mem⟩ := Finset.mem_filter.mp m
    have be : (!d) = bit D k := same _ mem _ (ok.color _ m).2
    have e : d = !(bit D k) := by rw [← be]; simp
    subst d
    exact ⟨(⟨⟨k,mem⟩,⟨u,(ok.color _ m).1⟩⟩,n),rfl⟩
  choose y hy using ex'
  let G := F.attach.image y
  have hit (v) (hv : v ∈ G) : dye D r v ∈ a.color := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hy]
    exact (Finset.mem_filter.mp u.property).1
  have safe : Wide.Valid (NegativeRoot D r) univ G :=
    ⟨fun _ _ => mem_univ _,fun x hx y hy c => ok.safe _ (hit x hx) _ (hit y hy)
      ((dye_clash D r x y).mpr c)⟩
  refine ⟨z,⟨G,safe⟩,fun x m k => hz k x m,?_⟩
  intro x m h
  let i : F := ⟨x,Finset.mem_filter.mpr ⟨m,h⟩⟩
  exact ⟨y i,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hy i⟩

theorem before_trans {path : Idx → Branch T.tree} (sides : ∀ i n d, T.AlongTree (path i) n d)
    {a b c : Tag Idx} (ma : Present path a) (mb : Present path b) (mc : Present path c)
    (ab : Before path a b) (bc : Before path b c) : Before path a c := by
  obtain ⟨i,d,x⟩ := a
  obtain ⟨j,e,y⟩ := b
  obtain ⟨k,f,z⟩ := c
  obtain rfl : i = j := ab.1
  obtain rfl : i = k := bc.1
  obtain rfl : d = e := ab.2.1
  obtain rfl : d = f := bc.2.1
  let D : Plan T Idx := ⟨fun _ _ => d,path,sides⟩
  exact (before_node D (k := i) ⟨x,ma⟩ ⟨z,mc⟩).mpr
    ((pos D i).trans ((before_node D (k := i) ⟨x,ma⟩ ⟨y,mb⟩).mp ab)
      ((before_node D (k := i) ⟨y,mb⟩ ⟨z,mc⟩).mp bc))

end
end Moore.Relative
