import PaperII.PositionMap

/-! # Ground sets representing successive cardinalities -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

/-- A bound for the next cardinal. This bound need not remain initial. -/
def jump (P : Type) (κ : K) := Order.succ (max κ #P)

/-- Output labels include the bound itself and codes for all subsets
named over the prefix. -/
abbrev Label (P : Type) (κ : K) :=
  Index (jump P κ) ⊕ Set (Index κ × P)

abbrev Block (P : Type) [Preorder P] (κ : K) :=
  Map P κ (Index (jump P κ)) (Label P κ)

abbrev Token (P : Type) (κ : K) := ∀ o : Preorder P, @Block P o κ

structure Entry where
  token : Type
  current : K
  target : K

variable [LinearOrder J]

def advance (θ : K) (i : J) (h : ∀ j, j < i → Entry) : Entry :=
  let P := ∀ j (l : j < i), (h j l).token
  let κ := max θ (⨆ j : Iio i, (h j j.property).target)
  ⟨Token P κ,κ,jump P κ⟩

structure Plan (θ : K) (J : Type) [LinearOrder J] where
  A : J → Type
  base : J → K
  formula : ∀ i, base i = max θ
    (⨆ j : Iio i, jump (Prefix A j.val) (base j.val))
  tokens : ∀ i, A i = Token (Prefix A i) (base i)

theorem plan (θ : K) (J : Type) [LinearOrder J] [WellFoundedLT J] :
    Nonempty (Plan θ J) := by
  let E : J → Entry := wellFounded_lt.fix (C := fun _ => Entry) (advance θ)
  have eq (i : J) : E i = advance θ i (fun j _ => E j) := WellFounded.fix_eq ..
  let A := fun j => (E j).token
  let b := fun j => (E j).current
  have cur (i : J) : b i = max θ (⨆ j : Iio i, (E j).target) :=
    congrArg Entry.current (eq i)
  have tgt (i : J) : (E i).target = jump (Prefix A i) (b i) := by
    rw [cur]
    exact congrArg Entry.target (eq i)
  refine ⟨⟨A,b,?_,?_⟩⟩
  · intro i
    rw [cur]
    exact congrArg (max θ) (congrArg iSup (funext fun j : Iio i => tgt j.val))
  intro i
  rw [cur]
  exact congrArg Entry.token (eq i)

namespace Plan
variable (L : Plan θ J)

abbrev goal (i : J) := jump (Prefix L.A i) (L.base i)

theorem start (i : J) : θ ≤ L.base i :=
  (le_max_left _ _).trans_eq (L.formula i).symm

theorem step (i : J) : L.base i < L.goal i :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

theorem width (i : J) : #(Prefix L.A i) < L.goal i :=
  (le_max_right _ _).trans_lt (Order.lt_succ _)

theorem earlier {i j : J} (l : i < j) : L.goal i ≤ L.base j :=
  (le_ciSup Cardinal.bddAbove_of_small (⟨i,l⟩ : Iio j)
    (f := fun t : Iio j => L.goal t.val)).trans ((le_max_right _ _).trans_eq (L.formula j).symm)

theorem increasing : StrictMono L.base := fun i _ l => (L.step i).trans_le (L.earlier l)

abbrev token (i : J) : L.A i ≃ Token (Prefix L.A i) (L.base i) :=
  Equiv.cast (L.tokens i)

theorem occupied : ∀ i, Nonempty (L.A i) :=
  fun i => ⟨(L.token i).symm (fun o => by let _ := o; exact default)⟩

def read (i : J) (o : Preorder (Prefix L.A i)) (x : L.A i) :
    @Block (Prefix L.A i) o (L.base i) := L.token i x o

theorem encode (i : J) (o : Preorder (Prefix L.A i)) :
    Function.Surjective (L.read i o) := by
  intro m
  let D : Token (Prefix L.A i) (L.base i) := fun t => by let _ := t; exact default
  refine ⟨(L.token i).symm (Function.update D o m),?_⟩
  simp only [read,Equiv.apply_symm_apply,Function.update_self]

end Plan

namespace Plan
variable (L : Plan θ J)

abbrev localOrder (i : J) (o : Preorder (Prefix L.A i)) (p : Prefix L.A i) :
    Preorder (L.A i) :=
  let _ := o
  let _ : Preorder (Block (Prefix L.A i) (L.base i)) := Map.order p
  Preorder.lift (L.read _ o)

theorem stronger (i : J) (o : Preorder (Prefix L.A i)) (p q : Prefix L.A i)
    (l : o.le p q) (x y : L.A i) (h : (L.localOrder i o q).le x y) :
    (L.localOrder i o p).le x y :=
  let _ := o
  Map.Refines.down (G := L.read i o x) (H := L.read i o y) h l

abbrev Rel (i : J) (h : ∀ j, j < i → Preorder (Prefix L.A j)) (p q : Prefix L.A i) :=
  ∀ j (l : j < i), (L.localOrder j (h j l) (before p l)).le (p j l) (q j l)

/-- Transitivity follows from coherence with shorter prefixes. The
fallback makes the recursive operator total on arbitrary trial orders. -/
@[instance_reducible] def prefixStep (i : J) (h : ∀ j, j < i → Preorder (Prefix L.A j)) :
    Preorder (Prefix L.A i) :=
  if ok : ∀ p q r, L.Rel i h p q → L.Rel i h q r → L.Rel i h p r then
    { le := L.Rel i h
      le_refl := fun _ j l => (L.localOrder _ (h j l) _).le_refl _
      le_trans := ok }
  else Preorder.lift (fun _ => ())

variable [WellFoundedLT J]

instance prior (i : J) : Preorder (Prefix L.A i) := wellFounded_lt.fix
    (C := fun j => Preorder (Prefix L.A j)) L.prefixStep i

theorem prefix_le (i : J) (p q : Prefix L.A i) :
    (L.prior i).le p q ↔ L.Rel i (fun j _ => L.prior j) p q := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ok : ∀ p q r, L.Rel i (fun j _ => L.prior j) p q →
        L.Rel i (fun j _ => L.prior j) q r → L.Rel i (fun j _ => L.prior j) p r := by
      intro p q r a b j l
      apply (L.localOrder _ (L.prior j) (before p l)).le_trans _ (q j l) _ (a j l)
      exact L.stronger _ _ _ (before q l)
        ((ih j l _ _).mpr (fun k e => a k (e.trans l))) _ _ (b j l)
    have e : L.prior i = L.prefixStep i (fun j _ => L.prior j) := WellFounded.fix_eq ..
    rw [e,prefixStep,dite_eq_left ok]
    rfl

def full : Full L.A where
  atStage i := L.localOrder i (L.prior i)
  down i p q a x y h := L.stronger i (L.prior i) p q ((L.prefix_le i p q).mpr a) x y h

end Plan

namespace Plan
variable [WellFoundedLT J] (L : Plan θ J)

abbrev Whole := ∀ i, L.A i
instance order : Preorder L.Whole := L.full.order
instance occupiedWhole : Nonempty L.Whole := ⟨fun i => Classical.choice (L.occupied i)⟩

abbrev decode (i : J) := L.read i (L.prior i)
abbrev first (i : J) (u : L.Whole) : Prefix L.A i := front u i

theorem le_row {r s : L.Whole} (h : r ≤ s) (i : J) :
    Map.Refines (L.first i r) (L.decode i (r i)) (L.decode i (s i)) := h i

theorem le_first {r s : L.Whole} (h : r ≤ s) (i : J) :
    L.first i r ≤ L.first i s := (L.prefix_le ..).mpr (fun j _ => h j)

theorem le_before {i j : J} (d : i < j) {r s : Prefix L.A j} (h : r ≤ s) :
    before r d ≤ before s d :=
  (L.prefix_le ..).mpr (fun a l => (L.prefix_le j _ _).mp h a (l.trans d))

/-- Reuse the entire tail above a prescribed stronger prefix. -/
def replace (i : J) (u : L.Whole) (a : Prefix L.A i) : L.Whole :=
  fun j => if h : j < i then a j h else u j

omit [WellFoundedLT J] in
@[simp] theorem replace_first (i : J) (u : L.Whole) (a : Prefix L.A i) :
    L.first i (L.replace i u a) = a := by
  funext j h
  exact dite_eq_left h

omit [WellFoundedLT J] in
theorem replace_before {j i : J} (h : j < i) (u : L.Whole) (a : Prefix L.A i) :
    L.first j (L.replace i u a) = before a h := by
  funext k l
  exact dite_eq_left (l.trans h)

theorem replace_le (i : J) (u : L.Whole) (a : Prefix L.A i)
    (l : a ≤ L.first i u) : L.replace i u a ≤ u := by
  intro j
  change Map.Refines (L.first j (L.replace i u a))
    (L.decode j (L.replace i u a j)) (L.decode j (u j))
  by_cases h : j < i
  · rw [L.replace_before h,show L.replace i u a j = a j h from dite_eq_left h]
    exact (L.prefix_le _ _ _).mp l _ h
  rw [show L.replace i u a j = u j from dite_eq_right h]
  exact fun _ _ _ _ b => b

def proj (i : J) : Projection L.Whole (Prefix L.A i) where
  proj := L.first i
  mono _ _ h := L.le_first h i
  lift u a l := ⟨L.replace i u a,L.replace_le i u a l,(L.replace_first i u a).le⟩

end Plan

end PaperII.Position
end
