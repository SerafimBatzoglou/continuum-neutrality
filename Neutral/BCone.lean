import Moore.PhiBoolean
/-! The Boolean-valued B-special reduction. Start with color names
for arbitrary tree tables. Branch decisions assert cofinally many
same-color extensions above the specified node on every subcone. -/
namespace Neutral.BName
open Moore Moore.Branches Moore.PhiTree Set
open Continuum (Value CCC)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {T : Input P}
  {f : P → Node → ℕ → Prop} {p q : P} {t x y z : Node} {n : ℕ}

structure BColor (T : Input P) (f : P → Node → ℕ → Prop) : Prop where
  dense : ∀ p x, ∃ q ≤ p, ∃ n, f q x n
  down : ∀ {p q x n}, q ≤ p → f p x n → f q x n
  single : ∀ {p x n m}, f p x n → f p x m → n = m
  fork : ∀ {p x y z n}, Rel T p x y → Rel T p x z → f p x n → f p y n → f p z n →
    y.1 ≤ z.1 → Rel T p y z

def Colored (P : Type) [Preorder P] :=
  ∀ T : Input P, TreeLaw T → ∃ f, BColor T f

structure Cone (T : Input P) (f : P → Node → ℕ → Prop) (p : P) (t y : Node) : Prop where
  rel : Rel T p t y
  tint : ∃ n, f p t n ∧ f p y n

theorem Cone.down (B : BColor T f) (a : Cone T f p t y) (l : q ≤ p) : Cone T f q t y :=
  ⟨a.rel.down l,let ⟨n,b,c⟩ := a.tint; ⟨n,B.down l b,B.down l c⟩⟩

theorem Cone.le (B : BColor T f) (a : Cone T f p t y) (b : Cone T f p t z)
    (l : y.1 ≤ z.1) : Rel T p y z := by
  obtain ⟨n,u,v⟩ := a.tint
  obtain ⟨m,g,h⟩ := b.tint
  exact B.fork a.rel b.rel u v (B.single g u ▸ h) l

def Reaches (T : Input P) (f : P → Node → ℕ → Prop) (t : Node) (p : P) (x : Node) :=
  ∀ q ≤ p, ∀ i : Level, ∃ r ≤ q, ∃ z : Node, i ≤ z.1 ∧ Cone T f r t z ∧ Rel T r x z

theorem Reaches.down (a : Reaches T f t p x) (l : q ≤ p) : Reaches T f t q x :=
  fun _ k => a _ (k.trans l)

theorem Reaches.path (u : TreeLaw T) (B : BColor T f) (a : Reaches T f t p x) :
    Path T p (Reaches T f t) := by
  refine ⟨fun _ l h => h.down l,?_,?_,?_⟩
  · intro q l i
    obtain ⟨r,k,z,m,v,_⟩ := a q l i
    obtain ⟨s,b,y,e,w⟩ := u.pred (u.dom v.rel).2 i m
    refine ⟨s,b.trans k,y,e,?_⟩
    intro d h j
    obtain ⟨r',c,z',n,v',_⟩ := a d (h.trans (b.trans (k.trans l))) (max j z.1)
    exact ⟨r',c,z',(le_max_left ..).trans n,v',u.trans (w.down (c.trans h))
      (Cone.le B (v.down B (c.trans (h.trans b))) v' ((le_max_right ..).trans n))⟩
  · intro q y _ h
    apply Value.regular
    intro r k
    obtain ⟨s,b,_,_,_,v⟩ := h r k y.1
    exact ⟨s,b,(u.dom v).1⟩
  intro q y z _ v w l
  apply Value.regular
  intro r k
  obtain ⟨s,b,m,_,g,h⟩ := v r k y.1
  obtain ⟨d,c,n,f',g',h'⟩ := w s (b.trans k) m.1
  exact ⟨d,c.trans b,u.compare (u.trans (h.down c) (Cone.le B (g.down B c) g' f')) h' l⟩

end
end Neutral.BName
