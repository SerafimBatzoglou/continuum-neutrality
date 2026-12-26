import Moore.Subiteration
import Moore.Readout

/-!
The product of selected trees and specializing forcings. A tag names
a component of a disjoint union of trees. There may be arbitrarily many
tags. The ccc assumption adds just one tree at a time to the base.
-/
namespace Moore.Mixed
open Moore.Branches Moore.Fiber Set
open Continuum (CCC Compatible)
variable {P X K : Type} [Preorder P] {T : Tree X}

def Comp (T : Tree X) (x y : X) : Prop := T.rel x y ∨ T.rel y x

theorem below_common {x y z : X} (u : T.rel x z) (v : T.rel y z) : Comp T x y :=
  (le_total _ _).imp (unique_below u v) (unique_below v u)

theorem above_compatible {x y z w : X} (u : T.rel x z) (v : T.rel y w)
    (zw : Comp T z w) : Comp T x y :=
  zw.elim (fun h => below_common (T.trans u h) v) (fun h => below_common u (T.trans v h))

/-- Splitting immediately above each node. -/
def Split (T : Tree X) : Prop :=
  ∀ x y, T.rel x y → x ≠ y → ∃ z, T.rel x z ∧
    ∀ w, T.rel x w → x ≠ w → Comp T z w → ¬Comp T w y

def Immediate (T : Tree X) (x y : X) : Prop :=
  T.rel x y ∧ x ≠ y ∧ ∀ z, T.rel x z → T.rel z y → x = z ∨ z = y

theorem split_of_two (h : ∀ x, ∃ v w, Immediate T x v ∧ Immediate T x w ∧ v ≠ w) :
    Split T := by
  have below {x y z} (im : Immediate T x z) (xy : T.rel x y) (ne : x ≠ y)
      (c : Comp T z y) : T.rel z y := by
    rcases c with h'|h'
    · exact h'
    · exact (im.2.2 _ xy h').elim (fun e => (ne e).elim) (fun e => e ▸ T.refl _)
  intro x y xy ne
  obtain ⟨v,w,hv,hw,vw⟩ := h x
  have pick : ∃ z, Immediate T x z ∧ ¬ T.rel z y := by
    by_cases h' : T.rel v y
    · refine ⟨w,hw,fun hy => ?_⟩
      rcases below_common h' hy with c|c
      · exact (hw.2.2 v hv.1 c).elim hv.2.1 vw
      · exact (hv.2.2 w hw.1 c).elim hw.2.1 (Ne.symm vw)
    · exact ⟨v,hv,h'⟩
  obtain ⟨z,hz,hzy⟩ := pick
  refine ⟨z,hz.1,?_⟩
  intro u xu nu cmp uy
  exact hzy (below hz xy ne (above_compatible (below hz xu nu cmp) (T.refl y) uy))

structure Family (P : Type) [Preorder P] (T : Tree X) (tag : X → K) : Prop where
  const : ∀ {x y}, T.rel x y → tag x = tag y
  split : Split T
  base : CCC P
  one : ∀ {I : Type} [Uncountable I] (p : I → P) (x : I → X),
    (∀ i j, tag (x i) = tag (x j)) →
      ∃ i j, i ≠ j ∧ Compatible (p i) (p j) ∧ Comp T (x i) (x j)

def Grants (T : Tree X) (_ : P) (x y : X × ℕ) := ¬Wide.Clash T x y

def forks (P : Type) [Preorder P] (T : Tree X) : Fork (Grants (P := P) T) where
  down _ h := h
  symm h c := h c.symm
  low x := {v | T.rel v.1 x.1}
  small x := by
    apply ((Wide.predecessor_countable T x.1).prod (countable_univ (α := ℕ))).mono
    exact fun _ h => ⟨h,mem_univ _⟩
  law := by
    intro p x y z _ _ _ good ne lo hi zx zy
    have hit (w : X × ℕ) (l : ¬T.rel z.1 w.1) (a : Apart (Grants T) p w z) :
        w.2 = z.2 ∧ T.rel w.1 z.1 := by
      have bad : Wide.Clash T w z := not_not.mp (a p le_rfl)
      rcases bad with ⟨eq,_⟩|⟨_,e,cmp⟩
      · exact (l (by rw [eq]; exact T.refl _)).elim
      · exact ⟨e,cmp.resolve_right l⟩
    obtain ⟨u,rx⟩ := hit x lo zx
    obtain ⟨v,ry⟩ := hit y hi zy
    have e := u.trans v.symm
    exact good (.inr ⟨fun k => ne (Prod.ext k e),e,below_common rx ry⟩)

variable {tag : X → K}

/-- A chain of compatible decisions would give an antichain by splitting
off it one node at a time. All choices are made on the base preorder. -/
theorem no_chain (H : Family P T tag) {I : Type} [Uncountable I]
    (p : I → P) (x : I → X)
    (bad : ∀ i j, i ≠ j → Compatible (p i) (p j) →
      x i ≠ x j ∧ Comp T (x i) (x j)) : False := by
  classical
  let S := {i | ∃ j, Compatible (p i) (p j) ∧ T.rel (x i) (x j) ∧ x i ≠ x j}
  have big : ¬S.Countable := by
    intro cnt
    have un : Uncountable (↥(Sᶜ : Set I)) := subtype_uncountable
      (fun h => not_countable_univ (by simpa using cnt.union h))
    obtain ⟨i,j,ne,h⟩ := ccc_pair H.base (fun i : ↥(Sᶜ : Set I) => p i)
    obtain ⟨neq,r|r⟩ := bad i j (fun e => ne (Subtype.ext e)) h
    · exact i.property ⟨j,h,r,neq⟩
    · exact j.property ⟨i,by obtain ⟨q,u,v⟩ := h; exact ⟨q,v,u⟩,r,Ne.symm neq⟩
  have := subtype_uncountable big
  choose y cy r ne using fun i : S => i.property
  choose q u v using cy
  choose z xz off using fun i : S => H.split _ _ (r i) (ne i)

  have cmp {i j : I} (h : Compatible (p i) (p j)) : Comp T (x i) (x j) := by
    by_cases e : i = j
    · exact Or.inl (e ▸ T.refl _)
    exact (bad i j e h).2
  have conflict (i j : S) (c : Compatible (q i) (q j)) (h : Comp T (z i) (z j))
      (l : T.rel (x i) (x j)) (n : x i ≠ x j) : False := by
    obtain ⟨d,di,dj⟩ := c
    exact off i (x j) l n (above_compatible (T.refl _) (xz j) h)
      (cmp ⟨d,dj.trans (u j),di.trans (v i)⟩)
  obtain ⟨b,hb⟩ := large_cone H.base q
  have U := hb b le_rfl
  have hh := subtype_uncountable U
  obtain ⟨⟨k,ck⟩⟩ := (inferInstance : Nonempty {i | Compatible b (q i)})
  obtain ⟨d,db,dk⟩ := ck
  let L := {i | Compatible d (q i)}
  have uc : Uncountable L := subtype_uncountable (hb d db)
  have eq (i : L) : tag (z i) = tag (x k) := by
    obtain ⟨w,wd,wi⟩ := i.property
    have c : Compatible (p i.val) (p k) :=
      ⟨w,wi.trans (u i.val),wd.trans (dk.trans (u k))⟩
    exact (H.const (xz i)).symm.trans ((cmp c).elim H.const fun h => (H.const h).symm)
  obtain ⟨i,j,ij,c,h⟩ := H.one (fun i : L => q i) (fun i => z i)
    (fun i j => (eq i).trans (eq j).symm)
  obtain ⟨a,ai,aj⟩ := c
  have diff : i.val.val ≠ j.val.val := fun e => ij (Subtype.ext (Subtype.ext e))
  obtain ⟨n,g|g⟩ := bad _ _ diff ⟨a,ai.trans (u _),aj.trans (u _)⟩
  · exact conflict i j ⟨a,ai,aj⟩ h g n
  · exact conflict j i ⟨a,aj,ai⟩ (Or.symm h) g (Ne.symm n)

theorem singles (H : Family P T tag) : Singles (Grants (P := P) T) := by
  intro I inst p x _
  obtain ⟨s,hu,col⟩ := thin_countable (fun i => (x i).2)
  have un := subtype_uncountable hu
  by_contra hn
  refine no_chain H (fun i : s => p i) (fun i => (x i).1) ?_
  intro i j ne c
  obtain ⟨q,u,v⟩ := c
  have hit : Wide.Clash T (x i) (x j) := by
    by_contra h
    exact hn ⟨i,j,fun e => ne (Subtype.ext e),q,u,v,h⟩
  rcases hit with ⟨_,nc⟩ | ⟨a,_,b⟩
  · exact (nc (col i i.property j j.property)).elim
  · exact ⟨a,b⟩

structure Color (T : Tree X) where
  val : Finset (X × ℕ)
  ok : Wide.Valid T univ val

instance : Preorder (Color T) where
  le p q := q.val ⊆ p.val
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ u v := v.trans u

theorem mixed_ccc (H : Family P T tag) : CCC (P × Color T) := by
  apply Moore.FS.ccc_of_pair
  intro I inst f
  obtain ⟨i,j,ne,p,u,v,across⟩ := finite_entries H.base (forks P T) (singles H)
    (fun i => (f i).1) (fun i => (↑(f i).2.val : Set (X × ℕ)))
    (fun i => (f i).2.val.finite_toSet) (fun i => (f i).2.ok.2)
  have cp : Wide.Compatible T univ (f i).2.val (f j).2.val := by
    by_contra hn
    obtain ⟨x,hx,y,hy,bad⟩ := Wide.clash_of_incompatible (f i).2.ok (f j).2.ok hn
    exact across x hx y hy bad
  obtain ⟨w,hw,wi,wj⟩ := cp
  exact ⟨i,j,ne,(p,⟨w,hw⟩),⟨u,wi⟩,⟨v,wj⟩⟩

end Moore.Mixed
