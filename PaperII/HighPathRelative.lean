import PaperII.HighPathHull

/-!
# Relative properness and dense presentations

The lift of master conditions composes through a finite sequence. It
is also invariant under recoding a dense family, provided recoding
preserves the prefix and the dense presentation has refinements with
unchanged prefix.
-/
namespace PaperII.HighPath
open Continuum Set
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {P Q R : Type} {O : Preorder P} {F : Preorder Q} {G : Preorder R}
  {π : Q → P} {η : R → Q} {σ : R → P}

theorem descend {X Y : Type} {A : Set X → Prop} {f : X → Y}
    (inj : Function.Injective f) (h : Often fun m => A (f ⁻¹' m)) : Often A := by
  obtain ⟨k,hk⟩ := h
  let e : X ↪ Y := ⟨f,inj⟩
  refine ⟨Moore.Iteration.Skolem.induced k e,?_⟩
  intro m c l
  obtain ⟨s,a,b,rfl⟩ := Moore.Iteration.Skolem.ambient k e c l
  exact hk _ a b

def RelativeAt (O : Preorder P) (F : Preorder Q) (π : Q → P) (m : Set (Tag P Q)) :=
  ∀ p, Generic O (Tag.past ⁻¹' m) (Tag.before ⁻¹' m) p →
    ∀ x, Tag.next x ∈ m → O.le p (π x) →
      ∃ y, π y = p ∧ F.le y x ∧ Generic F (Tag.next ⁻¹' m) (Tag.after ⁻¹' m) y

def Relative (O : Preorder P) (F : Preorder Q) (π : Q → P) := Often (RelativeAt O F π)

theorem lift_iff {E : Type} {H : Preorder (P × Option E)} :
    Lift O H ↔ Relative O H Prod.fst := by
  constructor
  · intro h
    refine Often.mono h ?_
    intro m k p g x l u
    obtain ⟨a,d,b⟩ := k p g x l u
    exact ⟨(p,a),rfl,d,b⟩
  intro h
  refine Often.mono h ?_
  intro m k p g x l u
  obtain ⟨⟨q,a⟩,rfl,d,b⟩ := k p g x l u
  exact ⟨a,d,b⟩

inductive Three (P Q R : Type)
  | low : P → Three P Q R
  | mid : Q → Three P Q R
  | high : R → Three P Q R
  | lowD : Set P → Three P Q R
  | midD : Set Q → Three P Q R
  | highD : Set R → Three P Q R

namespace Three
def left : Tag P Q → Three P Q R
  | .past p => low p
  | .before s => lowD s
  | .next q => mid q
  | .after t => midD t

def right : Tag Q R → Three P Q R
  | .past q => mid q
  | .before s => midD s
  | .next r => high r
  | .after t => highD t

def outer : Tag P R → Three P Q R
  | .past p => low p
  | .before s => lowD s
  | .next r => high r
  | .after t => highD t

theorem linj : Function.Injective (left (P := P) (Q := Q) (R := R)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [left]

theorem rinj : Function.Injective (right (P := P) (Q := Q) (R := R)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [right]

theorem oinj : Function.Injective (outer (P := P) (Q := Q) (R := R)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [outer]

theorem proj (η : R → Q) :
    Often fun m : Set (Three P Q R) => ∀ x, high x ∈ m → mid (η x) ∈ m :=
  visit (fun _ _ => high.inj) fun x => Often.include_one (mid (η x))
end Three

open Three

theorem Relative.comp (a : Relative O F π) (b : Relative F G η) :
    Relative O G (π ∘ η) := by
  apply descend (oinj (Q := Q))
  refine ((pull_rule linj a).and ((pull_rule rinj b).and (proj η))).mono ?_
  rintro m ⟨l,r,e⟩ p k x h w
  obtain ⟨y,f,d,z⟩ := l p k (η x) (e x h) w
  obtain ⟨u,o,j,t⟩ := r y z x h d
  exact ⟨u,(congrArg π o).trans f,j,t⟩

structure Reindex (F : Preorder Q) (π : Q → P) (G : Preorder R) (σ : R → P)
    (η : R → Q) : Prop where
  fixed : ∀ y, π (η y) = σ y
  reflects : ∀ x y, G.le x y ↔ F.le (η x) (η y)
  dense : ∀ x, ∃ y, σ y = π x ∧ F.le (η y) x

theorem Relative.transfer (a : Relative O F π) (k : Reindex F π G σ η) :
    Relative O G σ := by
  apply descend (oinj (Q := Q))
  have push := visit (show Function.Injective (highD (P := P) (Q := Q) (R := R))
    from fun _ _ => highD.inj) fun D => Often.include_one (midD (η '' D))
  have hit := visit (show Function.Injective (highD (P := P) (Q := Q) (R := R))
    from fun _ _ => highD.inj) fun D =>
    visit (show Function.Injective mid from fun _ _ => mid.inj) fun x =>
      select high fun y => y ∈ D ∧ η y = x
  refine ((pull_rule linj a).and ((proj η).and (push.and hit))).mono ?_
  rintro m ⟨l,r,e,z⟩ p g x h w
  obtain ⟨y,f,d,u⟩ := l p g (η x) (r x h) (by rwa [k.fixed])
  obtain ⟨t,b,j⟩ := k.dense y
  refine ⟨t,b.trans f,(k.reflects _ _).mpr (F.le_trans _ _ _ j d),?_⟩
  intro D mem den v o
  have ds (s) : ∃ q ∈ η '' D, F.le q s := by
    obtain ⟨q,_,i⟩ := k.dense s
    obtain ⟨a,c,a'⟩ := den q
    exact ⟨_,mem_image_of_mem _ c,F.le_trans _ _ _ ((k.reflects _ _).mp a') i⟩
  obtain ⟨q,n,i,s,i',s'⟩ :=
    u _ (e _ mem) ds _ (F.le_trans _ _ _ ((k.reflects _ _).mp o) j)
  obtain ⟨a',g',c',rfl⟩ := z _ mem _ n i
  obtain ⟨b',_,j'⟩ := k.dense s
  exact ⟨_,g',c',b',(k.reflects _ _).mpr (F.le_trans _ _ _ j' i'),
    (k.reflects _ _).mpr (F.le_trans _ _ _ j' s')⟩

theorem Relative.proper (a : Relative O F π) (h : @Moore.PhiTree.Proper P O) :
    @Moore.PhiTree.Proper Q F := by
  obtain ⟨X,f,d,k,i,c,m⟩ := h
  let _ := O
  let _ := F
  let Y := Tag P Q ⊕ X
  let enc : Tag P Q → Y := Sum.inl
  let elem : X → Y := Sum.inr
  have close : Often fun s : Set Y => ∀ z : Finset X, (↑z : Set X) ⊆ elem ⁻¹' s →
      k z ⊆ elem ⁻¹' s := by
    let r : Moore.Iteration.Skolem.Rule X := fun l => ⟨k l.toFinset,c _⟩
    have g : Often (Moore.Iteration.Skolem.Closed r) := ⟨r,fun _ _ t => t⟩
    refine (pull_rule (f := elem) (fun _ _ => Sum.inr.inj) g).mono ?_
    intro s e z sub
    have l := e z.toList (fun _ b => sub (Finset.mem_toList.mp b))
    simpa [r] using l
  have back := visit (f := elem ∘ f) ((show Function.Injective elem from
    fun _ _ => Sum.inr.inj).comp i) fun p => Often.include_one (enc (.past p))
  have dens := visit (show Function.Injective (fun D => enc (.before D)) from
    fun _ _ e => Tag.before.inj (Sum.inl.inj e)) fun D => Often.include_one (elem (d D))
  have pj := visit (show Function.Injective (fun q => enc (.next q)) from
    fun _ _ e => Tag.next.inj (Sum.inl.inj e)) fun q => Often.include_one (elem (f (π q)))
  have cnt := Often.all (P := fun s : Set Y => s.Countable) (fun _ b => b)
  have r := pull_rule (f := enc) (fun _ _ => Sum.inl.inj) a
  refine of_often (fun q => enc (.next q)) (fun D => enc (.after D))
    (fun _ _ e => Tag.next.inj (Sum.inl.inj e)) ?_
  refine (cnt.and (close.and (back.and (dens.and (pj.and r))))).mono ?_
  rintro s ⟨b,g,x,y,z,u⟩ q e
  obtain ⟨p,l,t⟩ := m (elem ⁻¹' s) (b.preimage (fun _ _ => Sum.inr.inj)) g (π q) (z q e)
  have ok : Generic O (Tag.past ⁻¹' enc ⁻¹' s) (Tag.before ⁻¹' enc ⁻¹' s) p := by
    intro D n ds v o
    obtain ⟨a',j,w,b'⟩ := t D (y D n) (fun r => by
      obtain ⟨i',k',l'⟩ := ds r
      exact ⟨i',l',k'⟩) v o
    exact ⟨a',x a' w,j,b'⟩
  obtain ⟨r,_,k',j⟩ := u p ok q e l
  exact ⟨r,k',j⟩

end
end PaperII.HighPath
