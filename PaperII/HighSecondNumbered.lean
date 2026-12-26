import PaperII.HighSecondReadout

/-! # Boolean trees indexed by partially assigned labels

A relation can be named before its numbering is total. Whenever a
relation holds, a stronger condition exhibits the corresponding ground
nodes. Conversely, comparison of known nodes forces the relation.
This version of Moore.PsiTree allows both the domain and edges to vary.
-/
namespace PaperII.HighSecond
open Moore Moore.Branches Moore.PsiBool Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] {r h : Binary P} {p : P}

structure Numbered (P X : Type) [Preorder P] where
  tree : Tree X
  label : P → Level → X → Prop
  down : ∀ {p q i x}, q ≤ p → label p i x → label q i x
  single : ∀ {p i x y}, label p i x → label p i y → x = y
  inj : ∀ {p i j x}, label p i x → label p j x → i = j
  pred : ∀ {p i x y}, label p i x → tree.rel y x → ∃ q ≤ p, ∃ j, label q j y

namespace Numbered
variable (B : Numbered P X)

structure Graph (r h : Binary P) : Prop where
  read : ∀ {p i j}, (r (lv i) (lv j)).atCond p →
    ∃ q ≤ p, ∃ x y, B.label q i x ∧ B.label q j y ∧ B.tree.rel x y
  write : ∀ {p i j x y}, B.label p i x → B.label p j y → B.tree.rel x y →
    (r (lv i) (lv j)).atCond p
  height : ∀ {p i x}, B.label p i x → ∀ j, (h (lv i) (lv j)).atCond p ↔ B.tree.ht x = j

variable {B} (g : B.Graph r h)
include g

theorem Graph.truth (p : P) : (PsiBool.tree r h).atCond p := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun y => (imp_at ..).mpr ?_
    intro q _ a
    apply Value.regular
    intro s l
    obtain ⟨t,m,i,j,u,v,_⟩ := g.read ((r _ _).down l a)
    exact ⟨t,m,g.write u u (B.tree.refl _),g.write v v (B.tree.refl _)⟩
  · refine all_lv.mpr fun x => (imp_at ..).mpr ?_
    intro q _ a
    apply Value.regular
    intro s l
    obtain ⟨t,m,i,_,u,_⟩ := g.read ((r _ _).down l a)
    exact ⟨t,m,exO_at (lv_lt (B.tree.ht i)) ((g.height u _).mpr rfl)⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q _ w => (imp_at ..).mpr fun s m a => (imp_at ..).mpr ?_
    intro z k d
    obtain ⟨t,l,_,_,u,_⟩ := g.read ((r _ _).down (k.trans m) w)
    exact congrArg lv (((g.height u i).mp ((h _ _).down (l.trans k) a)).symm.trans
      ((g.height u j).mp ((h _ _).down l d)))
  · refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun z =>
      (imp_at ..).mpr fun q _ a => (imp_at ..).mpr ?_
    intro s m d
    apply Value.regular
    intro t l
    obtain ⟨u,ut,i,j,ui,uj,e⟩ := g.read ((r _ _).down (l.trans m) a)
    obtain ⟨v,vu,k,w,vk,vw,f⟩ := g.read ((r _ _).down (ut.trans l) d)
    obtain rfl := B.single (B.down vu uj) vk
    exact ⟨v,vu.trans ut,g.write (B.down vu ui) vw (B.tree.trans e f)⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q _ a => (imp_at ..).mpr fun s m d => (imp_at ..).mpr ?_
    intro z k e _ _ lt
    obtain ⟨t,l,_,_,u,v,f⟩ := g.read ((r _ _).down (k.trans m) a)
    obtain rfl := (g.height u i).mp ((h _ _).down (l.trans k) d)
    obtain rfl := (g.height v j).mp ((h _ _).down l e)
    exact (B.tree.mono f).not_gt ((lv_ord ..).mp lt)
  · refine all_lv.mpr fun x => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q _ a => (imp_at ..).mpr fun s m d => (imp_at ..).mpr ?_
    intro z k e
    apply Value.regular
    intro t l
    obtain ⟨u,b,y,_,hy,_⟩ := g.read ((r _ _).down (l.trans (k.trans m)) a)
    obtain rfl := (g.height hy j).mp ((h _ _).down (b.trans (l.trans k)) d)
    have le : i ≤ B.tree.ht y := le_of_not_gt fun a => e z le_rfl ((lv_ord ..).mpr a)
    obtain ⟨w,rel,ht⟩ := B.tree.pred _ _ le
    obtain ⟨v,c,j,hj⟩ := B.pred hy rel
    exact ⟨v,c.trans b,exO_at (lv_lt j) ⟨g.write hj (B.down c hy) rel,(g.height hj _).mpr ht⟩⟩
  refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun z => all_lv.mpr fun i =>
    (imp_at ..).mpr fun q _ a => (imp_at ..).mpr fun s m d =>
    (imp_at ..).mpr fun u k e => (imp_at ..).mpr ?_
  intro v j f
  obtain ⟨t,l,x',z',u,v',aa⟩ := g.read ((r _ _).down (j.trans (k.trans m)) a)
  obtain ⟨w,b,y',z'',c,hz,bb⟩ := g.read ((r _ _).down (l.trans (j.trans k)) d)
  obtain rfl := B.single (B.down b v') hz
  have cc := (g.height u _).mp ((h _ _).down (l.trans j) e)
  have dd := (g.height c _).mp ((h _ _).down (b.trans l) f)
  obtain rfl := B.tree.unique aa bb (cc.trans dd.symm)
  exact congrArg lv (B.inj (B.down b u) c)

theorem Graph.branch_at {b : O → Value P}
    (node : ∀ {q}, q ≤ p → ∀ i : Level, (b (lv i)).atCond q → (r (lv i) (lv i)).atCond q)
    (line : ∀ {q}, q ≤ p → ∀ {i j x y}, B.label q i x → B.label q j y →
      (b (lv i)).atCond q → (b (lv j)).atCond q → B.tree.rel x y ∨ B.tree.rel y x)
    (full : ∀ {q}, q ≤ p → ∀ i, ∃ s ≤ q, ∃ j x, B.label s j x ∧ B.tree.ht x = i ∧
      (b (lv j)).atCond s) : (branch r h b).atCond p := by
  refine ⟨g.truth p,all_lv.mpr fun i => (imp_at ..).mpr fun q l a =>
    all_lv.mpr fun j => (imp_at ..).mpr ?_,all_lv.mpr fun i => ?_⟩
  · intro t m c s k
    obtain ⟨u,us,x,_,ux,_⟩ := g.read ((r _ _).down (k.trans m) (node l i a))
    obtain ⟨v,vu,y,_,vy,_⟩ := g.read ((r _ _).down (us.trans k) (node (m.trans l) j c))
    have vt := vu.trans (us.trans k)
    have vx := B.down vu ux
    refine ⟨v,vu.trans us,?_⟩
    exact (line (vt.trans (m.trans l)) vx vy ((b _).down (vt.trans m) a)
      ((b _).down vt c)).imp (g.write vx vy) (g.write vy vx)
  apply Value.regular
  intro q l
  obtain ⟨s,m,j,x,hx,eq,e⟩ := full l i
  exact ⟨s,m,exO_at (lv_lt j) ⟨e,(g.height hx i).mpr eq⟩⟩

theorem Graph.special_at {f : Binary P}
    (total : ∀ {q}, q ≤ p → ∀ {i x}, B.label q i x →
      ∃ s ≤ q, ∃ n : ℕ, (f (lv i) n).atCond s)
    (safe : ∀ {q}, q ≤ p → ∀ {i j x y}, B.label q i x → B.label q j y → B.tree.rel x y →
      ∀ n : ℕ, (f (lv i) n).atCond q → (f (lv j) n).atCond q → i = j) :
    (specialize r h f).atCond p := by
  refine ⟨g.truth p,all_lv.mpr fun i => (imp_at ..).mpr ?_,
    all_lv.mpr fun i => all_lv.mpr fun j => all_num.mpr fun n =>
      (imp_at ..).mpr fun q l a => (imp_at ..).mpr fun t m d => (imp_at ..).mpr ?_⟩
  · intro q l a
    apply Value.regular
    intro s k
    obtain ⟨t,m,x,_,hx,_⟩ := g.read ((r _ _).down k a)
    obtain ⟨v,u,n,c⟩ := total (m.trans (k.trans l)) hx
    exact ⟨v,u.trans m,exO_at (Ordinal.natCast_lt_omega0 n) c⟩
  intro s k e
  obtain ⟨v,u,x,y,vx,vy,rel⟩ := g.read ((r _ _).down (k.trans m) a)
  exact congrArg lv (safe (u.trans (k.trans (m.trans l))) vx vy rel n
    ((f _ _).down (u.trans k) d) ((f _ _).down u e))

end Numbered
end
end PaperII.HighSecond
