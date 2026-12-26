import PaperII.HighPathNamed

/-!
# Adding Cohen reals over an arbitrary prefix

Any ground order admitting reductions to countable hulls works. A
finite Cohen condition reduces by restricting its support to the
coordinates represented in the hull. In the combined order the
prefix master is left unchanged.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Moore.Iteration.Skolem (Often)
open Neutral.Long.Mix (Name)

def Reduces (X : Type) [Preorder X] :=
  Often fun m : Set X => ∀ x, ∃ y ∈ m, ∀ z ∈ m, z ≤ y → Compatible x z

namespace Named
variable [Preorder X] [OrderTop X]

def denseAt (D : Set (P × Name P X)) (y : X) : Set P :=
  {t | ∃ z ∈ D, ∃ x ≤ y, t ≤ z.1 ∧ (z.2.val x).atCond t}

theorem dense {D : Set (P × Name P X)}
    (d : ∀ u, ∃ z ∈ D, (ground P X).order.le z u) (y : X) :
    ∀ t, ∃ u ∈ denseAt D y, u ≤ t := by
  intro t
  obtain ⟨z,k,l⟩ := d (t,Name.pure y)
  obtain ⟨u,s,x,b⟩ := z.2.total z.1
  exact ⟨u,⟨z,k,x,l.2 u s x y b rfl,s,b⟩,s.trans l.1⟩

abbrev Space (P X : Type) [Preorder P] := Tag P (P × Name P X) ⊕ X
def tag (t : Tag P (P × Name P X)) : Space P X := Sum.inl t
def obj (P : Type) [Preorder P] (x : X) : Space P X := Sum.inr x

omit [Preorder X] [OrderTop X] in
theorem oi : Function.Injective (obj P (X := X)) := fun _ _ => Sum.inr.inj

def ready (m : Set (Space P X)) :=
  ∀ D, tag (Tag.after D) ∈ m → ∀ y, obj P y ∈ m →
    tag (Tag.before (denseAt D y)) ∈ m ∧
    ∀ t, tag (Tag.past t) ∈ m → t ∈ denseAt D y →
      ∃ z, tag (Tag.next z) ∈ m ∧ z ∈ D ∧ ∃ x, obj P x ∈ m ∧ x ≤ y ∧
        t ≤ z.1 ∧ (z.2.val x).atCond t

omit [OrderTop X] in
theorem ready_often : Often (ready (P := P) (X := X)) := by
  apply visit (show Function.Injective (fun D : Set (P × Name P X) => tag (Tag.after D))
    from fun _ _ h => Tag.after.inj (Sum.inl.inj h))
  intro D
  apply visit oi
  intro y
  apply (Often.include_one (tag (Tag.before (denseAt D y)))).and
  apply visit (show Function.Injective (fun t : P =>
    tag (Tag.past (Q := P × Name P X) t)) from fun _ _ h => Tag.past.inj (Sum.inl.inj h))
  intro t
  by_cases h : t ∈ denseAt D y
  · obtain ⟨z,k,x,l,b,a⟩ := h
    exact ((Often.include_one (tag (Tag.next z))).and (Often.include_one (obj P x))).mono
      (fun _ ⟨s,u⟩ _ => ⟨z,s,k,x,u,l,b,a⟩)
  exact Often.all fun _ _ e => (h e).elim

theorem good (r : Reduces X) : (ground P X).Good := by
  apply descend (show Function.Injective (tag (P := P) (X := X)) from fun _ _ => Sum.inl.inj)
  refine (ready_often.and (pull_rule oi r)).mono ?_
  rintro m ⟨a,b⟩ p g y _ l
  refine ⟨(p,y.2),rfl,(ground P X).same l _,?_⟩
  intro D k d z o
  obtain ⟨u,j,x,f⟩ := z.2.total z.1
  obtain ⟨v,t,w⟩ := b x
  obtain ⟨h,s⟩ := a D k v t
  obtain ⟨q,e,n,u',r',l'⟩ := g _ h (dense d v) u (j.trans o.1)
  obtain ⟨z',i',d',x',v',t',j',f'⟩ := s _ e n
  obtain ⟨x'',h',k'⟩ := w x' v' t'
  exact ⟨z',i',d',(u',Name.pure x''),pure_le (r'.trans j) (Value.down _ r' f) h',
    pure_le (l'.trans j') (Value.down _ l' f') k'⟩

end Named

namespace FiniteSupport

variable {V A : Type}

def scope (l : List (Cohen V A)) := ⋃ x ∈ {p | p ∈ l}, x.supp

theorem small [Countable A] (l : List (Cohen V A)) :
    {p : Cohen V A | p.supp ⊆ scope l}.Countable := by
  have fin : (scope l).Finite := l.finite_toSet.biUnion (fun p _ => p.fin)
  let _ : Finite (scope l) := fin.to_subtype
  let S := {p : Cohen V A | p.supp ⊆ scope l}
  let f : S → scope l → Option A := fun p i => p.val.val i.val
  have inj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Cohen.ext
    funext i
    by_cases k : i ∈ scope l
    · exact congrFun h ⟨i,k⟩
    have a (r : S) : r.val.val i = none :=
      Classical.byContradiction fun e => k (r.property e)
    exact (a p).trans (a q).symm
  exact countable_coe_iff.mp inj.countable

theorem covered (m : Set (Cohen V A)) {s : Set V} (h : s.Finite) (k : s ⊆ ⋃ x ∈ m, x.supp) :
    ∃ l, (∀ x ∈ l, x ∈ m) ∧ s ⊆ scope l := by
  induction s,h using Set.Finite.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨x,t,v⟩ := mem_iUnion₂.mp (k (mem_insert _ _))
    obtain ⟨l,b,e⟩ := ih ((subset_insert _ _).trans k)
    refine ⟨x :: l,?_,?_⟩
    · intro q u
      rcases List.mem_cons.mp u with rfl|o
      · exact t
      exact b _ o
    intro j a
    rcases a with rfl|a
    · exact mem_iUnion₂.mpr ⟨x,List.mem_cons_self,v⟩
    obtain ⟨y,o,u⟩ := mem_iUnion₂.mp (e a)
    exact mem_iUnion₂.mpr ⟨y,List.mem_cons_of_mem _ o,u⟩

theorem reduces (V A : Type) [Countable A] : Reduces (Cohen V A) := by
  refine ⟨fun l => ⟨_,small l⟩,?_⟩
  intro m _ c x
  let S := ⋃ y ∈ m, y.supp
  have r : (x.restrict S).supp ⊆ S := by
    intro i k
    by_contra e
    exact k (ite_eq_right e)
  obtain ⟨l,k,e⟩ := covered m (x.restrict S).fin r
  refine ⟨_,c l k e,?_⟩
  intro z p u
  apply Cohen.compat
  intro i o
  have k : i ∈ S := mem_iUnion₂.mpr ⟨z,p,o.2⟩
  have g : (x.restrict S).val i = x.val i := ite_eq_left k
  have v : i ∈ (x.restrict S).supp := fun t => o.1 (g.symm.trans t)
  exact g.symm.trans (u i v).symm

end FiniteSupport

theorem cohen (P V A : Type) [Preorder P] [Countable A] :
    (Named.ground P (Cohen V A)).Good := Named.good (FiniteSupport.reduces V A)

open Cardinal

theorem cohen_size {ρ κ : K} (r : Weak.Room ρ) (b : κ < ρ) :
    #(Cohen.AddReals (Index κ)) < ρ := by
  have a : #(Index κ) < ρ := by rwa [mk_ord_toType]
  have c : #ℕ < ρ := mk_nat.trans_lt r.lower
  have d : #Bool < ρ := (lt_aleph0_of_finite _).trans r.lower
  exact (mk_le_of_injective (f := fun x : Cohen.AddReals (Index κ) => x.val)
    (fun _ _ e => Cohen.ext e)).trans_lt (r.arrow (r.prod a c) (r.opt d))

theorem cohen_reals (P : Type) [Preorder P] (κ : K) :
    @Moore.Iteration.SeparateReals _ (Named.ground P (Cohen.AddReals (Index κ))).order κ :=
  Named.separate (Moore.Iteration.cohen_reals (Projection.id _))

end
end PaperII.HighPath
