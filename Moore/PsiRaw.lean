import Moore.PsiKey
import Moore.Future

/-!
# Reading a mixed finite block in the Boolean algebra of the full forcing

The interface records the label in each condition and exact one-label
extensions which do not require new bit decisions. The basic density
proofs use only ground normality and a fresh natural color.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Moore.Mixed.Block
open Set

namespace RawRead

variable {I V : Type} {T : Template} {paths : I → Branch T.tree}

structure Block (P : Type) [Preorder P] (paths : I → Branch T.tree) (V : Type) where
  names : I × ℕ → Value P
  raw : P → Raw I V
  check : ∀ p, Check paths (fun u d => (decided (names u) d).atCond p) (raw p)
  mono : ∀ {p q}, p ≤ q → value paths (raw p) ≤ value paths (raw q)
  extend : ∀ (p : P) (r : Raw I V),
    Check paths (fun u d => (decided (names u) d).atCond p) r →
    value paths r ≤ value paths (raw p) → ∃ q ≤ p, raw q = r

variable (H : Block P paths V) (S : ∀ k n d, T.AlongTree (paths k) n d)
  (u : I × ℕ) (d : Bool)

def tag (u : I × ℕ) (d : Bool) (x : Level) : Tag I := (u,d,x)

theorem before {x y : T.along (paths u.1) u.2 d} :
    Before paths (tag u d x.val) (tag u d y.val) ↔ (S u.1 u.2 d).tree.rel x y := by
  rw [(S _ _ _).runs]
  simp [Before,tag,Subtype.ext_iff]

def seen (p : P) (i : Level) : Prop :=
  tag u d i ∈ OrderDual.ofDual (value paths (H.raw p)).1

def paintedAt (p : P) (i : Level) (n : ℕ) : Prop :=
  (tag u d i,n) ∈ (H.raw p).color

theorem seen_down {p q : P} (l : q ≤ p) (i : Level) (h : seen H u d p i) :
    seen H u d q i := (H.mono l).1 h

theorem paint_down {p q : P} (l : q ≤ p) (i : Level) (n : ℕ) (h : paintedAt H u d p i n) :
    paintedAt H u d q i n := (H.mono l).2.1 h

theorem vote_unique {x : Value P} {b c : Bool}
    (a : (decided x b).atCond p) (e : (decided x c).atCond p) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (a p le_rfl e).elim
  · exact (e p le_rfl a).elim
  · rfl

theorem seen_tip (i : Level) (a : seen H u d p i) :
    ∃ x y : T.along (paths u.1) u.2 d, x.val = i ∧
      tag u d y.val ∈ (H.raw p).branch ∧ (S u.1 u.2 d).tree.rel x y := by
  obtain ⟨v,⟨k,b,j⟩,h,eq,be,t⟩ := a
  change u = k at eq
  change d = b at be
  subst k b
  exact ⟨⟨i,v⟩,⟨j,((H.check p).branch _ h).1⟩,rfl,h,
    (before S u d).mp ⟨rfl,rfl,t⟩⟩

theorem seen_pair (i j : Level) (a : seen H u d p i) (b : seen H u d p j) :
    Rel (S u.1 u.2 d).tree i j ∨ Rel (S u.1 u.2 d).tree j i := by
  obtain ⟨x,y,rfl,h,xy⟩ := seen_tip H S u d i a
  obtain ⟨z,w,rfl,k,zw⟩ := seen_tip H S u d j b
  have e := (H.check p).unique _ h _ k rfl
  have yw : y = w := Subtype.ext (congrArg (fun a => a.2.2) e)
  subst w
  rcases le_total ((S u.1 u.2 d).tree.ht x) ((S u.1 u.2 d).tree.ht z) with m|m
  · exact Or.inl ⟨x.property,z.property,unique_below xy zw m⟩
  · exact Or.inr ⟨z.property,x.property,unique_below zw xy m⟩

theorem safe (x y : T.along (paths u.1) u.2 d) (h : (S u.1 u.2 d).tree.rel x y)
    (n : ℕ) (a : paintedAt H u d p x.val n) (b : paintedAt H u d p y.val n) : x = y := by
  by_contra ne
  have e : tag u d x.val ≠ tag u d y.val := fun e =>
    ne (Subtype.ext (congrArg (fun a => a.2.2) e))
  exact (H.check p).safe _ a _ b (Or.inr ⟨e,rfl,Or.inl ((before S u d).mpr h)⟩)

theorem paint_dense (v : (decided (H.names u) d).atCond p)
    (x : T.along (paths u.1) u.2 (!d)) :
    ∃ q ≤ p, ∃ n, paintedAt H u (!d) q x.val n := by
  let r := H.raw p
  let t := tag u (!d) x.val
  by_cases e : ∃ n : ℕ, (t,n) ∈ r.color
  · exact ⟨p,le_rfl,e⟩
  obtain ⟨n,fresh⟩ := Infinite.exists_notMem_finset (r.color.image Prod.snd)
  have no (a : Entry I) (m : a ∈ r.color) : ¬ Conflict paths (t,n) a := by
    rintro (⟨z,_⟩|⟨_,eq,_⟩)
    · exact e ⟨a.2,by rw [show t = a.1 from z]; exact m⟩
    · exact fresh ((show n = a.2 from eq).symm ▸ Finset.mem_image_of_mem Prod.snd m)
  let s : Raw I V := {r with color := insert (t,n) r.color}
  have chk := H.check p
  have ok : Check paths (fun u d => (decided (H.names u) d).atCond p) s := by
    refine ⟨chk.branch,chk.unique,?_,?_⟩
    · intro a m
      rcases Finset.mem_insert.mp m with rfl|k
      · refine ⟨x.property,?_⟩
        change (decided (H.names u) (!(!d))).atCond p
        simpa using v
      exact chk.color _ k
    · intro a m b k
      rcases Finset.mem_insert.mp m with rfl|m <;> rcases Finset.mem_insert.mp k with rfl|k
      · simp [Conflict]
      · exact no _ k
      · intro conflict
        apply no _ m
        exact conflict.imp (fun z => ⟨z.1.symm,Ne.symm z.2⟩)
          (fun z => ⟨Ne.symm z.1,z.2.1.symm,z.2.2.symm⟩)
      exact chk.safe _ m _ k
  have le : value paths s ≤ value paths r :=
    ⟨le_rfl,fun _ m => Finset.mem_insert_of_mem m,le_rfl⟩
  obtain ⟨q,l,a⟩ := H.extend p s ok le
  refine ⟨q,l,n,?_⟩
  rw [paintedAt,a]
  exact Finset.mem_insert_self _ _

theorem anchor (v : (decided (H.names u) d).atCond p)
    (root : Nonempty (T.along (paths u.1) u.2 d)) :
    ∃ x : T.along (paths u.1) u.2 d, ∀ a ∈ (H.raw p).branch, a.1 = u → a = tag u d x.val := by
  by_cases e : ∃ a ∈ (H.raw p).branch, a.1 = u
  · obtain ⟨⟨k,b,i⟩,m,z⟩ := e
    change k = u at z
    subst k
    obtain ⟨a,t⟩ := (H.check p).branch _ m
    have eq : b = d := vote_unique t v
    subst b
    exact ⟨⟨i,a⟩,fun b hb z => (H.check p).unique _ hb _ m z⟩
  exact ⟨root.some,fun a ha z => (e ⟨a,ha,z⟩).elim⟩

theorem height_dense (v : (decided (H.names u) d).atCond p)
    (root : Nonempty (T.along (paths u.1) u.2 d))
    (normal : ∀ x α, ∃ y, (S u.1 u.2 d).tree.rel x y ∧ α ≤ (S u.1 u.2 d).tree.ht y)
    (i : Level) :
    ∃ q ≤ p, ∃ y : T.along (paths u.1) u.2 d, (S u.1 u.2 d).tree.ht y = i ∧
      seen H u d q y.val := by
  obtain ⟨x,a⟩ := anchor H u d v root
  obtain ⟨y,xy,ht⟩ := normal x i
  let r := H.raw p
  let t := tag u d y.val
  let f := r.branch.filter (fun b => b.1 ≠ u)
  let s : Raw I V := {r with branch := insert t f}
  have chk := H.check p
  have ok : Check paths (fun u d => (decided (H.names u) d).atCond p) s := by
    refine ⟨?_,?_,chk.color,chk.safe⟩
    · intro b m
      rcases Finset.mem_insert.mp m with rfl|k
      · exact ⟨y.property,v⟩
      exact chk.branch _ (Finset.mem_filter.mp k).1
    · intro b m c k eq
      rcases Finset.mem_insert.mp m with rfl|m <;> rcases Finset.mem_insert.mp k with rfl|k
      · rfl
      · exact ((Finset.mem_filter.mp k).2 eq.symm).elim
      · exact ((Finset.mem_filter.mp m).2 eq).elim
      exact chk.unique _ (Finset.mem_filter.mp m).1 _ (Finset.mem_filter.mp k).1 eq
  have le : value paths s ≤ value paths r := by
    refine ⟨?_,le_rfl,le_rfl⟩
    rintro ⟨k,b,j⟩ ⟨pr,c,hc,h⟩
    refine ⟨pr,?_⟩
    by_cases e : c.1 = u
    · obtain rfl := a c hc e
      have ku : k = u := h.1
      have bd : b = d := h.2.1
      subst k b
      have hx := (before S u d (x := ⟨j,pr⟩) (y := x)).mp h
      exact ⟨t,Finset.mem_insert_self _ _,(before S u d (x := ⟨j,pr⟩) (y := y)).mpr
        ((S _ _ _).tree.trans hx xy)⟩
    exact ⟨c,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc,e⟩),h⟩
  obtain ⟨q,l,e⟩ := H.extend p s ok le
  obtain ⟨z,m,n⟩ := (S _ _ _).tree.pred y i ht
  refine ⟨q,l,z,n,?_⟩
  rw [seen,e]
  exact ⟨z.property,t,Finset.mem_insert_self _ _,(before S u d).mpr m⟩

def onBranch (i : O) : Value P := Value.close fun p => ∃ d, seen H u d p (lev i)

def color (i n : O) : Value P := Value.close fun p => ∃ d, paintedAt H u d p (lev i) (number n)

include S in
theorem onBranch_at (v : (decided (H.names u) d).atCond p) (i : Level)
    (a : (onBranch H u (lv i)).atCond p) :
    ∃ q ≤ p, seen H u d q i := by
  rw [onBranch,lev_lv] at a
  obtain ⟨q,l,b,e⟩ := a p le_rfl
  obtain ⟨_,y,_,m,_⟩ := seen_tip H S u b i e
  have eq : b = d := vote_unique ((H.check q).branch _ m).2 (Value.down _ l v)
  exact ⟨q,l,eq ▸ e⟩

theorem color_at (v : (decided (H.names u) d).atCond p) (i : Level) (n : ℕ)
    (a : (color H u (lv i) n).atCond p) :
    ∃ q ≤ p, paintedAt H u (!d) q i n := by
  rw [color,lev_lv,number_nat] at a
  obtain ⟨q,l,b,e⟩ := a p le_rfl
  have eq : (!b) = d := vote_unique ((H.check q).color _ e).2 (Value.down _ l v)
  have f : b = (!d) := by rw [← eq]; simp
  exact ⟨q,l,f ▸ e⟩

theorem law (v : (decided (H.names u) d).atCond p)
    (root : Nonempty (T.along (paths u.1) u.2 d))
    (normal : ∀ x α, ∃ y, (S u.1 u.2 d).tree.rel x y ∧ α ≤ (S u.1 u.2 d).tree.ht y) :
    BranchLaw (S u.1 u.2 d).tree p (onBranch H u) := by
  constructor
  · intro q l i j a b
    obtain ⟨r,k,x⟩ := onBranch_at H S u d (Value.down _ l v) i a
    obtain ⟨s,m,y⟩ := onBranch_at H S u d (Value.down _ (k.trans l) v) j (Value.down _ k b)
    exact seen_pair H S u d i j (seen_down H u d m i x) y
  · intro q l i
    obtain ⟨r,k,x,t,a⟩ := height_dense H S u d (Value.down _ l v) root normal i
    refine ⟨r,k,x,t,?_⟩
    rw [onBranch,lev_lv]
    exact fun s m => ⟨s,le_rfl,d,seen_down H u d m _ a⟩

theorem colors (v : (decided (H.names u) d).atCond p) :
    PaintLaw (S u.1 u.2 (!d)).tree p (color H u) := by
  constructor
  · intro q l x
    obtain ⟨r,k,n,a⟩ := paint_dense H u d (Value.down _ l v) x
    refine ⟨r,k,n,?_⟩
    rw [color,lev_lv,number_nat]
    exact fun s m => ⟨s,le_rfl,(!d),paint_down H u (!d) m _ _ a⟩
  · intro q l x y xy n a b
    obtain ⟨r,k,t⟩ := color_at H u d (Value.down _ l v) _ _ a
    obtain ⟨s,j,z⟩ := color_at H u d (Value.down _ (k.trans l) v) _ _ (Value.down _ k b)
    exact safe H S u (!d) x y xy n (paint_down H u (!d) j _ _ t) z

def laws (k : I) (root : ∀ n d, Nonempty (T.along (paths k) n d))
    (normal : ∀ n d x α, ∃ y, (S k n d).tree.rel x y ∧ α ≤ (S k n d).tree.ht y) :
    BitLaw (paths k) (S k) (fun n => H.names (k,n)) where
  path n := onBranch H (k,n)
  paint n := color H (k,n)
  branch n d _ v := law H S (k,n) d v (root n d) (normal n d)
  colors n d _ v := colors H S (k,n) d v

end RawRead

end
end Moore.PsiBool
