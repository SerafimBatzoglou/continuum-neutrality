import Neutral.DSlots

/-! Localize the arbitrary candidate for ω and the five finite tags.
On the invalid cones any output works. On the valid cones the graph
solver supplies all the fields in the actual bounded formula. -/
namespace Neutral.DBool
open Moore Moore.PsiBool
open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at inf_at)
open Continuum.Language (Matrix)
open Moore.Iteration (SecondUncountable Outcome)
open Moore.PhiTree.Boolean (env)
noncomputable section
variable {P : Type} [Preorder P] [Nonempty P] {θ τ : Cardinal.{0}} {p : P}


open Dependency (vars pre post)
def atTag (i : Fin 5) : Option (Fin 13) := some ⟨8 + i.val,by omega⟩

theorem tag_mem (u : In P) (e : Out P)
    (h : (truth (pre.compile vars) (env u e)).atCond p) :
    ∀ j, (u (atTag j) ∈ᴮ u none).atCond p := by
  have a : (truth (EvalSyntax.tagTest.compile vars) (env u e)).atCond p := h.2.2.2.1
  intro j
  fin_cases j
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2.1

theorem localize (u : In P) (e : Out P)
    (m : (u none =ᴮ ground P ω).atCond p)
    (h : (truth (pre.compile vars) (env u e)).atCond p) :
    ∃ q ≤ p, ∃ t : Tags, ∀ i, (u i =ᴮ replace u t i).atCond q := by
  have g (j : Fin 5) : (u (atTag j) ∈ᴮ family (below P ω)).atCond p := by
    rw [← ground_eq]
    exact mem_subst (eq_refl _ _) m (tag_mem u e h _)
  obtain ⟨q,l,y,v⟩ := PhiTree.Boolean.local_tuple _ (fun i => u (atTag i)) g
  choose t ht using fun i => lt_omega0.mp (y i).toOrd.property
  refine ⟨q,l,t,?_⟩
  rintro (_|i)
  · exact Value.down _ l m
  rw [replace]
  split
  · exact eq_refl _ _
  rename_i k
  let j : Fin 5 := ⟨i.val - 8,by omega⟩
  have eq : atTag j = some i := congrArg some (Fin.ext (by simp [j]; omega))
  have a : (u (atTag j) =ᴮ ground P (y j).toOrd.val).atCond q := v j
  rw [eq,ht] at a
  exact a

def Supply (P : Type) [Preorder P] (θ : Cardinal.{0}) : Prop :=
  ∀ (X : Data P) (t : Tags) (p : P), (eval X (nums t 0 0 ω₁ 0) pre).atCond p →
    ∃ q ≤ p, ∃ a b c δ, Bounds θ a b c δ ∧ ∃ Y : Data P,
      (eval (fill X Y) (nums t a b c δ) post).atCond q

theorem reshape (o : Outcome P θ τ) (s : Supply P θ) (u : In P) (e : Out P)
    (m : (u none =ᴮ ground P ω).atCond p)
    (h : (truth (pre.compile vars) (env u e)).atCond p)
    {a b c δ} (bnd : Bounds θ a b c δ) (d : Data P)
    (eq : e = outputs a b c δ d) :
    ∃ q ≤ p, ∃ w : Out P, (admitted w).atCond q ∧
      (truth (post.compile vars) (env u w)).atCond q := by
  subst e
  obtain ⟨r,k,t,v⟩ := localize u _ m h
  have eqn (w : Out P) (j) :
      (env u w j =ᴮ env (replace u t) w j).atCond r := by
    rcases j with _|(_|_)
    · exact eq_refl _ _
    · exact v _
    · exact eq_refl _ _
  have a' := truth_subst _ (Value.down _ k h) (eqn _)
  rw [compile pre_typed (sync bnd u t d),pre_fixed] at a'
  obtain ⟨q,l,x,y,z,i,b,Y,g⟩ := s _ _ _ a'
  let w := outputs x y z i Y
  refine ⟨q,l.trans k,w,small o.second b Y q,?_⟩
  have B : (truth (post.compile vars) (env (replace u t) w)).atCond q := by
    rw [compile post_typed (sync b u t Y)]
    exact g
  exact truth_subst _ B fun j => eq_flip (Value.down _ l (eqn _ j))

theorem positive (o : Outcome P θ τ) (s : Supply P θ) :
    Boolean.Positive (P := P) inside Dependency.dClaim := by
  intro u p h
  let w := outputs 0 0 ω₁ 0 (⊥ : Data P)
  let v : Dependency.SlotD → Obj P := env u w
  let cand := truth (Matrix.omega (vars 1)) v
  let gate := truth (pre.compile vars) v
  by_cases yes : ∃ r ≤ p, cand.atCond r ∧ gate.atCond r
  · obtain ⟨r,l,a,b⟩ := yes
    have eq : (u none =ᴮ ground P ω).atCond r :=
      omega_eq o v (vars 1) (Value.down _ l (h none)) a
    have z : Bounds θ 0 0 ω₁ 0 :=
      ⟨le_rfl,bot_le,bot_le,by rw [← ord_aleph]; exact ord_lt_ord.mpr o.second.larger,omega_pos _⟩
    obtain ⟨q,k,y,m,e⟩ := reshape o s u w eq b z ⊥ rfl
    refine ⟨q,k.trans l,y,(all_at ..).mp m,?_⟩
    change (truth ((Matrix.omega (vars 1)).imp
      ((pre.imp post).compile vars)) (env u y)).atCond q
    rw [truth_imp,Bounded.Test.compile,truth_imp]
    exact (imp_at ..).mpr fun _ d _ =>
      (imp_at ..).mpr fun _ g _ => Value.down _ (g.trans d) e
  have z : Bounds θ 0 0 ω₁ 0 :=
    ⟨le_rfl,bot_le,bot_le,by rw [← ord_aleph]; exact ord_lt_ord.mpr o.second.larger,omega_pos _⟩
  refine ⟨p,le_rfl,w,(all_at ..).mp (small o.second z ⊥ p),?_⟩
  change (truth ((Matrix.omega (vars 1)).imp ((pre.imp post).compile vars)) v).atCond p
  rw [truth_imp,Bounded.Test.compile,truth_imp]
  exact (imp_at ..).mpr fun _ l a => (imp_at ..).mpr fun r k b =>
    (yes ⟨r,k.trans l,Value.down _ k a,b⟩).elim

theorem closed (o : Outcome P θ τ) (s : Supply P θ) :
    Boolean.Forces P Dependency.dClaim := (Boolean.force_iff o).mpr (positive o s)

end
end Neutral.DBool
