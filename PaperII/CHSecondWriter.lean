import PaperII.CHSecondOrder

/-! # A writer at the word step and all subsequent projections -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

namespace Task
variable {R : Type} [Preorder R] {T : Task P} (e : Mix.Coding T.system E)
  (π : @Projection R (P × Option E) _ e.order)

def Served (T : Task P) (π : Projection R P) :=
  ∃ f : UBool.WriterName R, ∀ δ, AtLimit δ → ∀ p : R, ∃ q ≤ p, ∃ w : Writer,
    (T.test δ w).atCond (π.proj q) ∧ ∀ i < δ, (f i).pick q (w i)

def factor : Projection R P :=
  let _ := e.order
  {
  proj p := (π.proj p).1
  mono _ _ l := (π.mono l).1
  lift p q l := by
    obtain ⟨r,d,b⟩ := π.lift p (q,(π.proj p).2) (e.law.same l _)
    exact ⟨r,d,b.1⟩ }

def picks (i : I) (r : R) (a : Piece) :=
  let _ := e.order
  ∃ (p : P) (s : Part), (T.valid s).atCond p ∧ e.order.le (π.proj r) (pair e p s) ∧
    i < s.top ∧ s.words i = a

def writer (tot : Total P) : UBool.WriterName R := fun i =>
  let _ := e.order
  { pick := picks e π i
    down := by
      rintro _ _ _ l ⟨p,s,h,k,b,d⟩
      exact ⟨p,s,h,e.order.le_trans _ _ _ (π.mono l) k,b,d⟩
    one := by
      rintro r _ _ ⟨p,s,h,k,b,rfl⟩ ⟨q,t,g,m,v,rfl⟩
      obtain ⟨z,_,u,_,d⟩ := pairs e (π.proj r)
      exact ((pair_inv e h (e.order.le_trans _ _ _ d k)).2 i b).symm.trans
        ((pair_inv e g (e.order.le_trans _ _ _ d m)).2 i v)
    full := by
      intro r
      obtain ⟨p,_,s,g,h,m⟩ := dense e tot (π.proj r) i
      obtain ⟨u,l,w⟩ := π.lift r _ m
      exact ⟨u,l,_,p,s,h,w,g,rfl⟩ }

theorem serves (tot : Total P) : T.Served (factor e π) := by
  let _ := e.order
  refine ⟨writer e π tot,fun δ lim r => ?_⟩
  obtain ⟨p,_,s,g,h,m⟩ := dense e tot (π.proj r) δ
  obtain ⟨q,l,w⟩ := π.lift r _ m
  exact ⟨q,l,s.words,Value.down _ w.1 ((T.valid_at ..).mp h _ g.le lim),
    fun _ b => ⟨p,s,h,w,b.trans g,rfl⟩⟩

theorem serves_now (tot : Total P) : let _ := e.order; T.Served (proj e).map := by
  let _ := e.order
  exact serves e (Projection.id _) tot
end Task

end
end PaperII.CHSecond
