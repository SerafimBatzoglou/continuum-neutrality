import PaperII.HighPathMaximal

/-!
# No new rectangular branches

Record the node and the linked-cover index of a condition
deciding it. A common record at a sufficiently high level
contradicts the corresponding split.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rectangle
open Moore Moore.Branches Moore.PhiTree Cardinal
variable {R : Type} [Preorder R] {I : Type} {p q : P}
  {T : Input R} {r s : R} {κ : K}

namespace Gate
variable {g : Gate P R}
  {D : Decision (R × Label P I X)} {u v : R × Label P I X} {a b : Label P I X}

def hits (g : Gate P R) (u : R × Label P I X) (D : Decision (R × Label P I X))
    (e : Level ≃ Node) : Divide.End P (Label P I X) :=
  let _ := g.order I X
  fun j v i => ∃ r, g.base r = v.1 ∧ (r,v.2) ≤ u ∧ D (r,v.2) (j,(e i).1) ∧ g.mark r (e i).2

variable {e : Level ≃ Node} {i j : Level} {d : Test P R I X}

theorem Follows.disagree (law : TreeLaw T) (h : g.Follows T u D)
    (sep : Separates D d) (ht : d.ht ≤ j) (c : g.Covers a b d)
    {a' b' : Label P I X}
    (o : g.base r = p) (i' : (g.order I X).le (r,a') u)
    (j' : (g.order I X).le (s,b') u)
    (m : D (r,a') (j,i)) (n : D (s,b') (j,i))
    (k : Drop.Below p a' a) (l : Drop.Below p b' b)
    (z : R) (w : z ≤ r) (w' : z ≤ s) (t : z ≤ d.idx)
    (d0 : d.idx ≤ u.1) (x0 : Drop.Below (g.base d.idx) d.y u.2)
    (y0 : Drop.Below (g.base d.idx) d.z u.2) : False := by
  let _ := g.order I X
  obtain ⟨x,y,r1,r2,hx,hy,ne⟩ := sep
  have bp := (g.mono w).trans_eq o
  have by' : (z,a') ≤ (d.idx,d.y) :=
    ⟨t,fun q v i x h => k q (v.trans bp) i x (c.1 q (v.trans (g.mono t)) i x h)⟩
  have bz' : (z,b') ≤ (d.idx,d.z) :=
    ⟨t,fun q v i x h => l q (v.trans bp) i x (c.2 q (v.trans (g.mono t)) i x h)⟩
  have l1 : (z,a') ≤ (r,a') := ⟨w,fun _ _ _ _ g => g⟩
  have l2 : (z,b') ≤ (s,b') := ⟨w',fun _ _ _ _ g => g⟩
  have e1 : Rel T z x (j,i) :=
    h.chain (l1.trans i') (h.down ⟨d0,x0⟩ by' r1) (h.down i' l1 m) (hx.trans_le ht)
  have e2 : Rel T z y (j,i) :=
    h.chain (l2.trans j') (h.down ⟨d0,y0⟩ bz' r2) (h.down j' l2 n) (hy.trans_le ht)
  exact ne (law.unique e1 e2 (hx.trans hy.symm))

theorem Follows.divide (law : TreeLaw T) (h : g.Follows T u D) (n : ¬g.Old T u D)
    (tr : Neutral.Local.Traces P) (e : Level ≃ Node)
    (k0 : Drop.Below (g.base u.1) a u.2) (p : P) (lp : p ≤ g.base u.1) :
    ∃ q ≤ p, ∃ b c i, Drop.Below q b a ∧ Drop.Below q c a ∧
      Divide.Apart (Drop.block P I X) (g.hits u D e) q b c i := by
  obtain ⟨B,m⟩ := maximal g a u.1 D
  obtain ⟨b,c,o,z,ok,dense⟩ := h.predense n m tr ⟨le_rfl,k0⟩
  obtain ⟨q,l,j,w⟩ := m.prop.bound p
  have v := l.trans lp
  · refine ⟨q,l,b,c,j,fun _ k => o _ (k.trans v),fun _ k => z _ (k.trans v),?_⟩
    rintro i ij r a' b' c' tag x y ⟨t,rfl,f,f',tt⟩ ⟨s,o',u',h',ss⟩
    obtain ⟨y₀,i₀,j₀⟩ := g.linked t s _ o'.symm tt ss
    obtain ⟨d,d',y₁,i₁,j₁⟩ := dense y₀ (i₀.trans f.1)
    have ht := w _ d' ⟨_,(g.mono (i₁.trans i₀)).trans a',g.mono j₁⟩
    have k := m.prop.fits d d'
    have v' := g.mono k.1
    exact h.disagree law (m.prop.split _ d') (ht.le.trans ij) (ok d d') rfl f u' f' h'
      x.2 y.2 _ (i₁.trans i₀) (i₁.trans j₀) j₁ k.1
      (fun _ l i x h => k.2.1 _ l i x (k0 _ (l.trans v') i x h))
      (fun _ l i x h => k.2.2 _ l i x (k0 _ (l.trans v') i x h))


theorem old (law : TreeLaw T) (h : g.Follows T u D) (tr : Neutral.Local.Traces P)
    (r : SplitReady P κ) : g.Old T u D := by
  let _ := g.order I X
  let _ := (Drop.block P I X).order
  by_contra no
  obtain ⟨e⟩ := PhiTree.Boolean.relabel
  refine Divide.impossible (D := g.hits u D e) (u := (g.base u.1,u.2))
    ⟨?_,?_,?_⟩ (Drop.closed tr) tr r
  · rintro i ⟨p,a⟩ ⟨q,b⟩ z _ k ⟨t,l,o,n,m⟩
    obtain ⟨s,j,d,g'⟩ := g.lower _ q _ m (k.1.trans_eq l.symm)
    have w : (s,b) ≤ (t,a) := ⟨j,by rw [d]; exact k.2⟩
    exact ⟨s,d,w.trans o,h.down o w n,g'⟩
  · rintro i ⟨p,a⟩ v
    obtain ⟨t,l,k⟩ := g.lift _ p v.1
    have w : (t,a) ≤ u := ⟨l,by rw [k]; exact v.2⟩
    obtain ⟨⟨j,b⟩,m,⟨d,y⟩,z,f⟩ := h.dense _ w i
    change d = i at z
    subst d
    obtain ⟨s,r,k',a'⟩ := g.marked j
    have n : (s,b) ≤ (j,b) := ⟨r,fun _ _ _ _ g => g⟩
    have v' := n.trans m
    refine ⟨(g.base s,b),⟨(g.mono v'.1).trans_eq k,v'.2⟩,e.symm (y,k'),s,rfl,
      v'.trans w,?_,?_⟩
    · rw [e.apply_symm_apply]
      exact h.down (m.trans w) n f
    rw [e.apply_symm_apply]
    exact a'
  rintro ⟨p,a⟩ v
  apply Divide.mixed
  intro q k
  obtain ⟨a',l,n⟩ := totalize tr (q := g.base u.1) v.2
  obtain ⟨t,r,b,c,i,h',g',o⟩ := h.divide law no tr e l q (k.trans v.1)
  exact ⟨t,r,b,c,i,⟨le_rfl,fun x u i y m => h' x u i y (n x (u.trans (r.trans k)) i y m)⟩,
    ⟨le_rfl,fun x u i y m => g' x u i y (n x (u.trans (r.trans k)) i y m)⟩,o⟩

end Gate

end Rectangle

end
end PaperII.HighPath
