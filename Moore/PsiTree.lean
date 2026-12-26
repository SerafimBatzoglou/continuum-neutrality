import Moore.PsiBooks

/-!
# Boolean branches and specializations on fixed trees

The ground tree can be wide. Heights need agree with the ground
assignment only below the current condition. A branch and a coloring
can have genuinely Boolean membership graphs.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}

def lv (i : Level) : O := grd ω₁ i

theorem lv_lt (i : Level) : lv i < ω₁ := i.toOrd.property
theorem lv_ord (i j : Level) : lv i < lv j ↔ i < j := ToType.mk.symm.lt_iff_lt
theorem lv_inj : Function.Injective lv := Subtype.val_injective.comp ToType.mk.symm.injective

theorem all_lv {f : O → Value P} :
    (allO ω₁ f).atCond p ↔ ∀ i : Level, (f (lv i)).atCond p := allO_at ..

theorem all_num {f : O → Value P} :
    (allO ω f).atCond p ↔ ∀ n : ℕ, (f n).atCond p := by
  refine ⟨fun h n => all_inst (natCast_lt_omega0 n) h,fun h => (allO_at ..).mpr ?_⟩
  intro i
  obtain ⟨n,e⟩ := lt_omega0.mp i.toOrd.property
  change (f i.toOrd.val).atCond p
  rw [e]
  exact h n

variable {D : Set Level} {T : Tree D} {r h : Binary P}

def Rel (T : Tree D) (i j : Level) := ∃ u : i ∈ D, ∃ v : j ∈ D, T.rel ⟨i,u⟩ ⟨j,v⟩
def Ht (T : Tree D) (i k : Level) := ∃ u : i ∈ D, T.ht ⟨i,u⟩ = k

structure Diagram (T : Tree D) (p : P) (r h : Binary P) : Prop where
  rel : ∀ {q}, q ≤ p → ∀ i j : Level, (r (lv i) (lv j)).atCond q ↔ Rel T i j
  ht : ∀ {q}, q ≤ p → ∀ i j : Level, (h (lv i) (lv j)).atCond q ↔ Ht T i j

namespace Diagram
theorem top (b : Diagram T p r h) : (tree r h).atCond p := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun y => (imp_at ..).mpr ?_
    intro q l a
    obtain ⟨u,v,_⟩ := (b.rel l x y).mp a
    exact ⟨(b.rel l x x).mpr ⟨u,u,T.refl _⟩,(b.rel l y y).mpr ⟨v,v,T.refl _⟩⟩
  · refine all_lv.mpr fun x => (imp_at ..).mpr ?_
    intro q l a
    obtain ⟨u,_,_⟩ := (b.rel l x x).mp a
    exact exO_at (lv_lt (T.ht ⟨x,u⟩)) ((b.ht l x _).mpr ⟨u,rfl⟩)
  · refine all_lv.mpr fun x => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q l _ => (imp_at ..).mpr fun s m a => (imp_at ..).mpr ?_
    intro z k d
    obtain ⟨u,e⟩ := (b.ht (m.trans l) x i).mp a
    obtain ⟨_,f⟩ := (b.ht (k.trans (m.trans l)) x j).mp d
    exact congrArg lv (e.symm.trans f)
  · refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun z =>
      (imp_at ..).mpr fun q l a => (imp_at ..).mpr ?_
    intro s m d
    obtain ⟨u,_,e⟩ := (b.rel l x y).mp a
    obtain ⟨_,v,f⟩ := (b.rel (m.trans l) y z).mp d
    exact (b.rel (m.trans l) x z).mpr ⟨u,v,T.trans e f⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q l a => (imp_at ..).mpr fun s m d => (imp_at ..).mpr ?_
    intro z k e _ _ lt
    obtain ⟨_,_,f⟩ := (b.rel l x y).mp a
    obtain ⟨_,rfl⟩ := (b.ht (m.trans l) x i).mp d
    obtain ⟨_,rfl⟩ := (b.ht (k.trans (m.trans l)) y j).mp e
    exact (T.mono f).not_gt ((lv_ord ..).mp lt)
  · refine all_lv.mpr fun x => all_lv.mpr fun i => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q l _ => (imp_at ..).mpr fun s m d => (imp_at ..).mpr ?_
    intro z k e
    obtain ⟨u,rfl⟩ := (b.ht (m.trans l) x j).mp d
    have le : i ≤ T.ht ⟨x,u⟩ := le_of_not_gt fun a => e z le_rfl ((lv_ord ..).mpr a)
    obtain ⟨y,rel,ht⟩ := T.pred _ _ le
    have w := k.trans (m.trans l)
    exact exO_at (lv_lt y.val) ⟨(b.rel w _ _).mpr ⟨y.property,u,rel⟩,
      (b.ht w _ _).mpr ⟨y.property,ht⟩⟩
  · refine all_lv.mpr fun x => all_lv.mpr fun y => all_lv.mpr fun z => all_lv.mpr fun i =>
      (imp_at ..).mpr fun q l a => (imp_at ..).mpr fun s m d =>
      (imp_at ..).mpr fun u k e => (imp_at ..).mpr ?_
    intro v j f
    obtain ⟨_,_,aa⟩ := (b.rel l x z).mp a
    obtain ⟨_,_,bb⟩ := (b.rel (m.trans l) y z).mp d
    obtain ⟨_,cc⟩ := (b.ht (k.trans (m.trans l)) x i).mp e
    obtain ⟨_,dd⟩ := (b.ht (j.trans (k.trans (m.trans l))) y i).mp f
    exact congrArg (fun x : D => lv x.val) (T.unique aa bb (cc.trans dd.symm))
end Diagram

structure BranchLaw (T : Tree D) (p : P) (x : O → Value P) : Prop where
  chain : ∀ {q}, q ≤ p → ∀ i j : Level, (x (lv i)).atCond q → (x (lv j)).atCond q →
    Rel T i j ∨ Rel T j i
  full : ∀ {q}, q ≤ p → ∀ k, ∃ s ≤ q, ∃ i : D, T.ht i = k ∧ (x (lv i.val)).atCond s

structure PaintLaw (T : Tree D) (p : P) (f : Binary P) : Prop where
  full : ∀ {q}, q ≤ p → ∀ i : D, ∃ s ≤ q, ∃ n : ℕ, (f (lv i.val) n).atCond s
  safe : ∀ {q}, q ≤ p → ∀ i j : D, T.rel i j → ∀ n : ℕ, (f (lv i.val) n).atCond q →
    (f (lv j.val) n).atCond q → i = j

theorem BranchLaw.truth {x : O → Value P} (g : BranchLaw T p x) (b : Diagram T p r h) :
    (branch r h x).atCond p := by
  refine ⟨b.top,all_lv.mpr fun i => (imp_at ..).mpr fun q l a =>
    all_lv.mpr fun j => (imp_at ..).mpr ?_,all_lv.mpr ?_⟩
  · intro s k d
    have e := k.trans l
    have z := g.chain e i j (Value.down _ k a) d
    exact fun t m => ⟨t,le_rfl,z.imp ((b.rel (m.trans e) _ _).mpr) ((b.rel (m.trans e) _ _).mpr)⟩
  · intro k
    apply Value.regular
    intro q l
    obtain ⟨s,m,i,ht,u⟩ := g.full l k
    exact ⟨s,m,exO_at (lv_lt i.val) ⟨u,(b.ht (m.trans l) _ _).mpr ⟨i.property,ht⟩⟩⟩

theorem PaintLaw.truth {f : Binary P} (g : PaintLaw T p f) (b : Diagram T p r h) :
    (specialize r h f).atCond p := by
  refine ⟨b.top,all_lv.mpr fun i => (imp_at ..).mpr ?_,
    all_lv.mpr fun i => all_lv.mpr fun j => all_num.mpr fun n =>
      (imp_at ..).mpr fun q l a => (imp_at ..).mpr fun s k d => (imp_at ..).mpr ?_⟩
  · intro q l a
    obtain ⟨u,_,_⟩ := (b.rel l i i).mp a
    apply Value.regular
    intro z k
    obtain ⟨s,m,n,hit⟩ := g.full (k.trans l) ⟨i,u⟩
    exact ⟨s,m,exO_at (natCast_lt_omega0 n) hit⟩
  · intro z m e
    obtain ⟨u,v,rel⟩ := (b.rel l i j).mp a
    exact congrArg (fun x : D => lv x.val)
      (g.safe (m.trans (k.trans l)) ⟨i,u⟩ ⟨j,v⟩ rel n (Value.down _ m d) e)


end
end Moore.PsiBool
