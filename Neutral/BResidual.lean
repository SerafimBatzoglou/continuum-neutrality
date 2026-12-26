import Neutral.BRoot
/-! Pair the original color with the height number below the stable
bound for the first occurrence. The resulting decisions specialize
the residual even when membership is itself undecided initially. -/
namespace Neutral.BName
open Moore Moore.Branches Moore.PhiTree Set
open Continuum (Value CCC)
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {T : Input P}
  {f : P → Node → ℕ → Prop} {p q : P} {t x y z : Node} {n : ℕ}

def number (i : Level) := (countable_iff_exists_injOn.mp (segment_countable i)).choose

def Paint (e : Level ≃ Node) (T : Input P) (f : P → Node → ℕ → Prop)
    (p : P) (x : Node) (m : ℕ) :=
  (m = 0 ∧ ∀ q ≤ p, ¬ Survives T (entries e T f) q x) ∨
  (Survives T (entries e T f) p x ∧ ∃ t i n, First T f p t x ∧ LimitAt e T f p t i ∧
    f p x n ∧ m = Nat.pair n (number i x.1))

variable {e : Level ≃ Node}

theorem paint (u : TreeLaw T) (B : BColor T f) (e : Level ≃ Node) :
    Coloring T (entries e T f) (Paint e T f) where
  dense p x := by
    by_cases a : ∃ q ≤ p, Survives T (entries e T f) q x
    · obtain ⟨q,k,s⟩ := a
      obtain ⟨r,d,t,v⟩ := first u B s.1
      obtain ⟨w,g,i,j⟩ := bound e T f r t
      obtain ⟨n,_,m⟩ := v.cone.tint
      exact ⟨w,g.trans (d.trans k),_,.inr ⟨s.down (g.trans d),t,i,n,v.down B g,j,B.down g m,rfl⟩⟩
    exact ⟨p,le_rfl,0,.inl ⟨rfl,fun q k s => a ⟨q,k,s⟩⟩⟩
  down := by
    rintro p q x n l (⟨a,b⟩|⟨s,t,i,k,a,b,c,d⟩)
    · exact .inl ⟨a,fun _ m => b _ (m.trans l)⟩
    exact .inr ⟨s.down l,t,i,k,a.down B l,b.down l,B.down l c,d⟩
  unique := by
    rintro p x m n (⟨rfl,b⟩|⟨s,t,i,k,a,b,c,rfl⟩) (⟨rfl,h⟩|⟨v,w,j,l,d,h,g,rfl⟩)
    · rfl
    · exact (b p le_rfl v).elim
    · exact (h p le_rfl s).elim
    have z := B.single c g
    subst l
    have y := First.same u B a d (u.refl s.1) c g
    subst w
    rw [b.single h]
  separates := by
    intro p x y m s v r k l
    obtain ⟨_,t,i,n,a,b,c,rfl⟩ := k.resolve_left fun z => z.2 p le_rfl s
    obtain ⟨_,w,j,g,d,h,u',q⟩ := l.resolve_left fun z => z.2 p le_rfl v
    obtain ⟨rfl,e⟩ := Nat.pair_eq_pair.mp q
    have eq := First.same u B a d r c u'
    subst w
    have eq := b.single h
    subst j
    have inj : InjOn (number i) (Iic i) :=
      (countable_iff_exists_injOn.mp (segment_countable i)).choose_spec
    exact u.unique r (u.refl v.1) (inj (b.height B a.cone s) (b.height B d.cone v) e)

theorem certificate (cc : CCC P) (u : TreeLaw T) (B : BColor T f) : CertificateName T := by
  obtain ⟨e⟩ := PhiTree.Boolean.relabel
  exact ⟨_,_,exhaustive cc u B e,paint u B e⟩

open Moore.PhiTree.Boolean
open Continuum.Value (imp_at)
open Moore.Syntax (firstLimit)

theorem literal [Nonempty P] (cc : CCC P) (h : Colored P) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.phi) = ⊤ := by
  apply closed_top cc
  apply close_top cc Syntax.Lists.body
  intro v
  obtain ⟨f,B⟩ := h _ (tree (v 0) (v 1))
  obtain ⟨W,A,w,c⟩ := certificate cc (tree (v 0) (v 1)) B
  refine ⟨fun i => if i = 0 then listed W else painted (v 1) A,?_⟩
  rw [Syntax.Lists.body,eval,valid_eq,output_eq]
  apply top_unique
  exact fun p _ => (imp_at ..).mpr (fun q _ => output_of_certificate w c q)

end
end Neutral.BName
