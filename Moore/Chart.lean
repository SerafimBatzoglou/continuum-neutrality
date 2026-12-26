import Moore.Language

/-!
Two universally quantified relations represent order and height.
The diagonal of the order is the node set. Two more relations
encode the branch list, allowing empty rows, and the colors.
-/
namespace Moore.Syntax
open Branches Set

namespace Chart
variable (R Ht L F : Rel)

def D := {x | R x x}

def Valid : Prop :=
  (∀ x y, R x y → R x x ∧ R y y) ∧
  (∀ x, R x x → ∃ i, Ht x i) ∧
  (∀ x i j, R x x → Ht x i → Ht x j → i = j) ∧
  (∀ x y z, R x y → R y z → R x z) ∧
  (∀ x y i j, R x y → Ht x i → Ht y j → ¬ j < i) ∧
  (∀ y i j, R y y → Ht y j → (¬ j < i) → ∃ x, R x y ∧ Ht x i) ∧
  (∀ x y z i, R x z → R y z → Ht x i → Ht y i → x = y)

def Removed (x : Level) := ∃ i j, Ht x j ∧ i < j ∧ L i x

def Output : Prop :=
  (∀ i x y, L i x → L i y → R x y ∨ R y x) ∧
  (∀ i x j, L i x → ∃ y, L i y ∧ Ht y j) ∧
  (∀ x, R x x → ∃ n, n < firstLimit ∧ F x n) ∧
  (∀ x y n, R x y → F x n → F y n → x = y ∨ Removed Ht L x ∨ Removed Ht L y)

def Represents (T : Tree (D R)) :=
  (∀ x y, T.rel x y ↔ R x.val y.val) ∧
  ∀ x i, Ht x.val i ↔ T.ht x = i

variable {R Ht L F}

theorem realizes (v : Valid R Ht) : ∃ T : Tree (D R), Represents R Ht T := by
  obtain ⟨dom,full,func,trans,mono,pred,uni⟩ := v
  choose h he using fun x : D R => full x x.property
  have iff' (x : D R) (i) : Ht x i ↔ h x = i :=
    ⟨func _ _ _ x.property (he x),fun e => e ▸ he x⟩
  let T : Tree (D R) := {
    ht := h
    rel := fun x y => R x y
    refl := fun x => x.property
    trans := fun u v => trans _ _ _ u v
    mono := fun {x y} u => le_of_not_gt (mono _ _ _ _ u (he x) (he y))
    pred := by
      intro y i l
      obtain ⟨x,r,g⟩ := pred _ _ _ y.property (he y) l.not_gt
      let s : D R := ⟨x,(dom x y r).1⟩
      exact ⟨s,r,(iff' s i).mp g⟩
    unique := fun {x y z} u v e =>
      Subtype.ext (uni _ _ _ _ u v (he x) ((iff' y _).mpr e.symm)) }
  exact ⟨T,fun _ _ => Iff.rfl,iff'⟩

theorem row {T : Tree (D R)} (rep : Represents R Ht T) (out : Output R Ht L F)
    (i : Level) : ∃ B : Option (Branch T), ∀ x : D R, L i x ↔
      ∃ b, B = some b ∧ b.node (T.ht x) = x := by
  classical
  by_cases exists' : ∃ x, L i x
  · obtain ⟨x,hx⟩ := exists'
    have dom (t) (h : L i t) : t ∈ D R := (out.1 i t t h h).elim id id
    choose g hg ght using fun j => out.2.1 i x j hx
    let f (j) : D R := ⟨g j,dom _ (hg j)⟩
    have height (j) : T.ht (f j) = j := (rep.2 _ _).mp (ght j)

    have cmp (u v : D R) (hu : L i u) (hv : L i v) : T.rel u v ∨ T.rel v u :=
      (out.1 i u v hu hv).imp (rep.1 _ _).mpr (rep.1 _ _).mpr
    have ordered (u v : D R) (hu : L i u) (hv : L i v) (le : T.ht u ≤ T.ht v) :
        T.rel u v := by
      rcases cmp u v hu hv with h|h
      · exact h
      · have e := T.unique (T.refl u) h (le_antisymm le (T.mono h))
        rw [e]
        exact T.refl _
    let B : Branch T := ⟨f,height,fun {j k} l => ordered (f j) (f k) (hg _) (hg _)
      (by rw [height,height]; exact l)⟩
    refine ⟨some B,fun u => ⟨fun hu => ⟨B,rfl,?_⟩,?_⟩⟩
    · exact T.unique (ordered (f (T.ht u)) u (hg _) hu (height _).le)
        (T.refl u) (height _)
    · rintro ⟨b,e,t⟩
      obtain rfl := Option.some.inj e
      have a : L i (B.node (T.ht u)).val := hg _
      rwa [t] at a
  · exact ⟨none,fun x => ⟨fun h => (exists' ⟨_,h⟩).elim,by simp⟩⟩

theorem recover {T : Tree (D R)} (rep : Represents R Ht T)
    (out : Output R Ht L F) : Certificate T := by
  classical
  choose list hl using row rep out
  have total (x : D R) : ∃ n : ℕ, F x (number n) := by
    obtain ⟨i,fi,hi⟩ := out.2.2.1 _ x.property
    obtain ⟨n,rfl⟩ := (finite_val i).mp fi
    exact ⟨n,hi⟩
  choose f hf using total
  have no {x : D R} (h : x ∈ Residual list) : ¬Removed Ht L x := by
    rintro ⟨i,j,hj,l,b⟩
    obtain ⟨B,e,a⟩ := (hl i x).mp b
    exact h i (l.trans_eq ((rep.2 x j).mp hj).symm) B e a
  refine ⟨list,f,?_⟩
  intro x y hx hy r e
  have c := out.2.2.2 x y _ ((rep.1 _ _).mp r) (hf x) (by rw [e]; exact hf y)
  exact Subtype.ext (c.resolve_right (not_or.mpr ⟨no hx,no hy⟩))

theorem encode {T : Tree (D R)} (rep : Represents R Ht T) 
    (cert : Certificate T) : ∃ L F, Output R Ht L F := by
  classical
  obtain ⟨list,f,sep⟩ := cert
  let L : Rel := fun i x => ∃ b, list i = some b ∧ ∃ j, (b.node j).val = x
  let C : Rel := fun x n => ∃ y : D R, y.val = x ∧ number (f y) = n
  have rem (x : D R) (h : ¬Removed Ht L x) : x ∈ Residual list := by
    intro i l b e eq
    exact h ⟨i,T.ht x,(rep.2 _ _).mpr rfl,l,b,e,T.ht x,congrArg Subtype.val eq⟩
  refine ⟨L,C,?_,?_,?_,?_⟩
  · rintro i _ _ ⟨b,e,j,rfl⟩ ⟨c,g,k,rfl⟩
    obtain rfl := Option.some.inj (e.symm.trans g)
    exact (le_total j k).imp (fun h => (rep.1 _ _).mp (b.chain h))
      (fun h => (rep.1 _ _).mp (b.chain h))
  · rintro i _ j ⟨b,e,_⟩
    exact ⟨(b.node j).val,⟨b,e,j,rfl⟩,(rep.2 _ _).mpr (b.height j)⟩
  · intro x hx
    let y : D R := ⟨x,hx⟩
    exact ⟨number (f y),(finite_val _).mpr ⟨_,rfl⟩,y,rfl,rfl⟩
  · rintro _ _ _ r ⟨x,rfl,rfl⟩ ⟨y,rfl,e⟩
    by_cases h : Removed Ht L x.val ∨ Removed Ht L y.val
    · exact .inr h
    have a := not_or.mp h
    have inj : Function.Injective number := by
      intro i j hij
      apply Nat.cast_injective (R := Ordinal.{0})
      exact congrArg Subtype.val (Ordinal.ToType.mk.injective hij)
    exact .inl (congrArg Subtype.val (sep (rem x a.1) (rem y a.2) ((rep.1 _ _).mpr r)
      (inj e.symm)))

def Assertion := ∀ R Ht : Rel, ∃ L F, Valid R Ht → Output R Ht L F

theorem toPhi (h : Assertion) : Phi := by
  intro d T
  let R : Rel := fun x y => ∃ hx : x ∈ d, ∃ hy : y ∈ d, T.rel ⟨x,hx⟩ ⟨y,hy⟩
  let Ht : Rel := fun x i => ∃ hx : x ∈ d, T.ht ⟨x,hx⟩ = i
  have eq : D R = d := Set.ext fun x =>
    ⟨fun ⟨hx,_⟩ => hx,fun hx => ⟨hx,hx,T.refl _⟩⟩
  have v : Valid R Ht := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rintro x y ⟨hx,hy,_⟩
      exact ⟨⟨hx,hx,T.refl _⟩,hy,hy,T.refl _⟩
    · rintro x ⟨hx,_⟩
      exact ⟨_,hx,rfl⟩
    · rintro x i j _ ⟨_,rfl⟩ ⟨_,rfl⟩
      rfl
    · rintro x y z ⟨hx,_,u⟩ ⟨_,hz,w⟩
      exact ⟨hx,hz,T.trans u w⟩
    · rintro x y i j ⟨_,_,u⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
      exact (T.mono u).not_gt
    · rintro y i j _ ⟨hy,rfl⟩ lt
      obtain ⟨x,r,e⟩ := T.pred ⟨y,hy⟩ i (le_of_not_gt lt)
      exact ⟨x.val,⟨x.property,hy,r⟩,x.property,e⟩
    · rintro x y z i ⟨_,_,u⟩ ⟨_,_,w⟩ ⟨_,e⟩ ⟨_,g⟩
      exact congrArg Subtype.val (T.unique u w (e.trans g.symm))
  obtain ⟨L,F,out⟩ := h R Ht
  have back (s : Set Level) (e : D R = s) (U : Tree s)
      (a : ∀ x y, U.rel x y ↔ R x.val y.val) (b : ∀ x i, Ht x.val i ↔ U.ht x = i) :
      Certificate U := by
    subst s
    exact recover ⟨a,b⟩ (out v)
  exact back d eq T (fun x y => ⟨fun g => ⟨x.property,y.property,g⟩,fun ⟨_,_,g⟩ => g⟩)
    (fun x i => ⟨fun ⟨_,g⟩ => g,fun g => ⟨x.property,g⟩⟩)

theorem assertion_iff : Assertion ↔ Phi := by
  classical
  refine ⟨toPhi,fun h R Ht => ?_⟩
  by_cases v : Valid R Ht
  · obtain ⟨T,rep⟩ := realizes v
    obtain ⟨L,F,out⟩ := encode rep (h _ T)
    exact ⟨L,F,fun _ => out⟩
  · exact ⟨R,Ht,fun hv => (v hv).elim⟩

end Chart
end Moore.Syntax
