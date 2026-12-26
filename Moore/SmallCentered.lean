import Moore.SmallTraces

/-!
# Recovering prefixes of a named path from a directed family

Normalization matters. A positive decision for y and a positive
decision for x below y need only imply a dense set of decisions for
x. An arbitrary directed set need not meet that dense set.
-/

namespace Moore.PhiTree
open Moore.Branches Set Cardinal
open Continuum (CCC)
noncomputable section

variable {P : Type} [Preorder P] {T : Input P} {b : P} {D E : Decision P}
    {p q : P} {x y : Node}

theorem normalize_mono (u : normalize b D p x) (l : q ≤ p) : normalize b D q x :=
  ⟨l.trans u.1,fun r h => u.2 r (h.trans l)⟩

theorem Path.ancestor (h : Path T b D) (law : TreeLaw T)
    (v : normalize b D p y) (r : Rel T p x y) : normalize b D p x := by
  refine ⟨v.1,?_⟩
  intro q l
  obtain ⟨s,u,z,e,m⟩ := h.dense q (l.trans v.1) x.1
  obtain ⟨t,w,n⟩ := v.2 s (u.trans l)
  have zt := h.down (u.trans (l.trans v.1)) w m
  have tp := w.trans (u.trans l)
  have zy := h.chain (tp.trans v.1) zt n (e.trans_le (law.mono r))
  have eq := law.unique zy (r.down tp) e
  exact ⟨t,w.trans u,eq ▸ zt⟩

/-- One ground height bounds where a forced distinction occurs. -/
theorem Different.bound (diff : Different b D E) (d : Path T b D) (e : Path T b E)
    (law : TreeLaw T) (cc : CCC P) :
    ∃ i : Level, ∀ p z, i ≤ z.1 → normalize b D p z → ¬normalize b E p z := by
  let A := {q | q ≤ b ∧ ∃ x y, D q x ∧ E q y ∧ x.1 = y.1 ∧ x ≠ y}
  obtain ⟨U,sub,anti,hit⟩ := Continuum.antichain A
  choose a z hD hE ht ne using fun q : U => (sub q.property).2
  let _ : Countable U := (cc U anti).to_subtype
  obtain ⟨i,hi⟩ := exists_strict_bound (countable_range fun q => (a q).1)
  refine ⟨i,?_⟩
  intro p x ix dp ep
  obtain ⟨q,l,div⟩ := diff p dp.1
  obtain ⟨u,mu,r,rq,ru⟩ := hit q ⟨l.trans dp.1,div⟩
  let j : U := ⟨u,mu⟩
  obtain ⟨s,sr,v⟩ := dp.2 r (rq.trans l)
  obtain ⟨t,ts,w⟩ := ep.2 s (sr.trans (rq.trans l))
  have tu := ts.trans (sr.trans ru)
  have ub := (sub mu).1
  have low := (hi _ (mem_range_self j)).le.trans ix
  exact ne j (law.unique (d.chain (tu.trans ub) (d.down ub tu (hD j))
    (d.down (sr.trans (rq.trans (l.trans dp.1))) ts v) low)
      (e.chain (tu.trans ub) (e.down ub tu (hE j)) w ((ht j).symm.trans_le low)) (ht j))

namespace DirectedCover

def trace (G : Set P) (b : P) (D : Decision P) : Set Node :=
  {x | ∃ p ∈ G, normalize b D p x}

def past (T : Input P) (G : Set P) (y : Node) : Set Node :=
  {x | ∃ p ∈ G, Rel T p x y}

def cofinal (B : Set Node) : Prop := ∀ i, ∃ x ∈ B, i ≤ x.1

theorem some_cofinal {G : ℕ → Set P} (all : ∀ p, ∃ n, p ∈ G n)
    (d : Path T b D) : ∃ n, cofinal (trace (G n) b D) := by
  by_contra bad
  have fail (n : ℕ) : ∃ i, ∀ x ∈ trace (G n) b D, ¬i ≤ x.1 := by
    by_contra! h
    exact bad ⟨n,h⟩
  choose f hf using fail
  obtain ⟨i,hi⟩ := exists_strict_bound (countable_range f)
  obtain ⟨p,l,x,e,hx⟩ := d.dense b le_rfl i
  obtain ⟨n,m⟩ := all p
  exact hf n x ⟨p,m,l,fun q u => ⟨q,le_rfl,d.down l u hx⟩⟩
    ((hi _ (mem_range_self n)).le.trans_eq e.symm)

variable {G : Set P}

theorem restriction (dir : DirectedOn (· ≥ ·) G) (d : Path T b D) (law : TreeLaw T)
    (my : y ∈ trace G b D) {i : Level} (le : i ≤ y.1) :
    Restrictions.cut Prod.fst i (trace G b D) = Restrictions.cut Prod.fst i (past T G y) := by
  obtain ⟨q,mq,dy⟩ := my
  ext x
  constructor
  · rintro ⟨⟨p,mp,dx⟩,low⟩
    obtain ⟨r,mr,rp,rq⟩ := dir p mp q mq
    have rb := rp.trans dx.1
    have path := d.normalize_entry rb
    exact ⟨⟨r,mr,path.chain le_rfl (normalize_mono dx rp) (normalize_mono dy rq)
      (low.trans le)⟩,low⟩
  rintro ⟨⟨p,mp,xy⟩,low⟩
  obtain ⟨r,mr,rp,rq⟩ := dir p mp q mq
  exact ⟨⟨r,mr,d.ancestor law (normalize_mono dy rq) (xy.down rp)⟩,low⟩

theorem distinct (dir : DirectedOn (· ≥ ·) G) (d : Path T b D) (e : Path T b E)
    (law : TreeLaw T) (cc : CCC P) (diff : Different b D E)
    (unb : cofinal (trace G b D)) : trace G b D ≠ trace G b E := by
  intro eq
  obtain ⟨i,sep⟩ := diff.bound d e law cc
  obtain ⟨x,m,hi⟩ := unb i
  obtain ⟨p,mp,u⟩ := m
  obtain ⟨q,mq,v⟩ := (show x ∈ trace G b E from eq ▸ ⟨p,mp,u⟩)
  obtain ⟨r,_,rp,rq⟩ := dir p mp q mq
  exact sep r x hi (normalize_mono u rp) (normalize_mono v rq)

end DirectedCover
end
end Moore.PhiTree

