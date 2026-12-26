import Moore.ReadingGraphs
import Moore.Language

/-!
# Witness graphs as genuine members of H(ω₂)

The reading portion of the existential block consists of nine sets of small
tuples. Nested pair tests use only quantifiers bounded by a component of the
candidate tuple. The key and the input table comparison relation admit the
same representation.
-/

namespace Moore.Reading.Check
open Ordinal Cardinal Moore.Syntax Continuum.FiniteHeight Continuum.Language
noncomputable section

structure Repr (α : Type) where
  code : α → H
  inject : Function.Injective code
  size : #α ≤ base 1
  test : H → α → Prop
  exact : ∀ z i, test z i ↔ z = code i

namespace Repr

variable {α β : Type}

def memRel (R : Repr α) (z : H) (i : α) : Prop :=
  ∃ p, mem p z ∧ R.test p i

theorem represent (R : Repr α) (P : α → Prop) : ∃ z, ∀ i, R.memRel z i ↔ P i := by
  obtain ⟨z,hz⟩ := collect (fun t : Subtype P => R.code t.val)
    ((mk_subtype_le P).trans R.size)
  refine ⟨z,fun i => ?_⟩
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨t,e⟩ := (hz p).mp hp
    exact R.inject (e.trans ((R.exact _ _).mp h)) ▸ t.property
  · intro h
    exact ⟨R.code i,(hz _).mpr ⟨⟨i,h⟩,rfl⟩,(R.exact _ _).mpr rfl⟩

def prod (R : Repr α) (S : Repr β) : Repr (α × β) where
  code t := pair (R.code t.1) (S.code t.2)
  inject := fun _ _ e => Prod.ext (R.inject (pair_inj e).1) (S.inject (pair_inj e).2)
  size := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_le_of_le (aleph0_le_aleph _) R.size S.size
  test z t :=
    ∃ w, mem w z ∧ ∃ x, mem x w ∧ ∃ y, mem y w ∧
      Checks.Pair mem z x y ∧ R.test x t.1 ∧ S.test y t.2
  exact := by
    intro z t
    constructor
    · rintro ⟨_,_,x,_,y,_,hp,hx,hy⟩
      rw [pair_eq hp,(R.exact _ _).mp hx,(S.exact _ _).mp hy]
    · rintro rfl
      let x := R.code t.1
      let y := S.code t.2
      exact ⟨duo x y,(duo_valid (duo x x) (duo x y)).2.1,x,(duo_valid x y).1,y,
        (duo_valid x y).2.1,pair_valid x y,(R.exact _ _).mpr rfl,(S.exact _ _).mpr rfl⟩

def levels : Repr I where
  code := val
  inject := val_inj
  size := Branches.level_card.trans_le base_one.ge
  test z i := z = val i
  exact _ _ := Iff.rfl

def naturals : Repr ℕ where
  code n := val (number n)
  inject := by
    intro i j e
    have h := congrArg (fun n : I => n.toOrd.val) (val_inj e)
    simpa [number,ToType.toOrd] using h
  size := by rw [mk_nat,base_one]; exact aleph0_lt_aleph_one.le
  test z n := z = val (number n)
  exact _ _ := Iff.rfl

theorem small {c : O} (h : c < ω_ 2) : c.card ≤ base 1 := by
  apply Order.lt_succ_iff.mp
  rw [Continuum.FiniteHeight.succ]
  rw [← lt_ord,base,ord_aleph]
  simpa using h

def points {c : O} (h : c < ω_ 2) : Repr c.ToType where
  code x := Continuum.FiniteHeight.ord x.toOrd.val
    ((Ordinal.card_le_card x.toOrd.property.le).trans (small h))
  inject := by
    intro x y e
    apply ToType.mk.symm.injective
    apply Subtype.ext
    exact Ordinal.toZFSet_injective (congrArg Subtype.val e)
  size := (mk_toType c).trans_le (small h)
  test z x := z = Continuum.FiniteHeight.ord x.toOrd.val
    ((Ordinal.card_le_card x.toOrd.property.le).trans (small h))
  exact _ _ := Iff.rfl

end Repr

/-- Nine individual existential variables. -/
structure Witness where
  node : H
  rank : H
  mu : H
  first : H
  second : H
  last : H
  bit : H
  enum : H
  scan : H

open Moore.Reading.Check.Repr
local infixr:60 " ⊗ᵣ " => Repr.prod
local notation "Iᵣ" => Repr.levels
local notation "Nᵣ" => Repr.naturals

variable {a b c : O}

def Witness.graphs (h : c < ω_ 2) (w : Witness) : Graphs c where
  node i := {x | (Iᵣ ⊗ᵣ points h).memRel w.node (i,x)}
  rank i x j := (Iᵣ ⊗ᵣ points h ⊗ᵣ Iᵣ).memRel w.rank (i,x,j)
  mu i j := (Iᵣ ⊗ᵣ Iᵣ).memRel w.mu (i,j)
  first i j := (Iᵣ ⊗ᵣ Iᵣ).memRel w.first (i,j)
  second i j := (Iᵣ ⊗ᵣ Iᵣ).memRel w.second (i,j)
  last i j := (Iᵣ ⊗ᵣ Iᵣ).memRel w.last (i,j)
  bit i n := (Iᵣ ⊗ᵣ Nᵣ).memRel w.bit (i,n)
  enum i n j := (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ).memRel w.enum (i,n,j)
  scan δ j k i v := (Iᵣ ⊗ᵣ Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ).memRel w.scan (δ,j,k,i,v)

theorem graphs_onto (h : c < ω_ 2) : Function.Surjective (Witness.graphs h) := by
  intro R
  obtain ⟨n,hn⟩ := (Iᵣ ⊗ᵣ points h).represent (fun t => t.2 ∈ R.node t.1)
  obtain ⟨r,hr⟩ := (Iᵣ ⊗ᵣ points h ⊗ᵣ Iᵣ).represent (fun t => R.rank t.1 t.2.1 t.2.2)
  obtain ⟨m,hm⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => R.mu t.1 t.2)
  obtain ⟨p,hp⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => R.first t.1 t.2)
  obtain ⟨q,hq⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => R.second t.1 t.2)
  obtain ⟨s,hs⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => R.last t.1 t.2)
  obtain ⟨d,hd⟩ := (Iᵣ ⊗ᵣ Nᵣ).represent (fun t => R.bit t.1 t.2)
  obtain ⟨e,he⟩ := (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ).represent (fun t => R.enum t.1 t.2.1 t.2.2)
  obtain ⟨f,hf⟩ := (Iᵣ ⊗ᵣ Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ).represent
    (fun t => R.scan t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
  refine ⟨⟨n,r,m,p,q,s,d,e,f⟩,?_⟩
  cases R
  simp only [Witness.graphs,Graphs.mk.injEq]
  exact ⟨funext fun i => Set.ext fun x => hn (i,x),
    funext fun i => funext fun x => funext fun j => propext (hr (i,x,j)),
    funext fun i => funext fun j => propext (hm (i,j)),
    funext fun i => funext fun j => propext (hp (i,j)),
    funext fun i => funext fun j => propext (hq (i,j)),
    funext fun i => funext fun j => propext (hs (i,j)),
    funext fun i => funext fun j => propext (hd (i,j)),
    funext fun i => funext fun n => funext fun j => propext (he (i,n,j)),
    funext fun δ => funext fun j => funext fun k => funext fun i => funext fun v =>
      propext (hf (δ,j,k,i,v))⟩

def tableOf (z : H) : Table := fun i n j => (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ).memRel z (i,n,j)
def keyOf (z : H) : Set I := {i | levels.memRel z i}

theorem table_onto : Function.Surjective tableOf := by
  intro P
  obtain ⟨z,h⟩ := (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ).represent (fun t => P t.1 t.2.1 t.2.2)
  exact ⟨z,funext fun i => funext fun n => funext fun j => propext (h (i,n,j))⟩

theorem key_onto : Function.Surjective keyOf := by
  intro A
  obtain ⟨z,h⟩ := levels.represent (fun i => i ∈ A)
  exact ⟨z,Set.ext h⟩

theorem prefix_iff_H (hc : ω₁ < c) (h : c < ω_ 2) {A : Set I} {C : LadderTable}
    {t d : H} (ht : tableOf t = table C) (hd : keyOf d = A) :
    PrefixReads C a b c hc A ↔ ∃ w : Witness, (w.graphs h).Valid (tableOf t) a b (keyOf d) := by
  rw [ht,hd,Graphs.prefix_iff_graphs hc]
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨w,rfl⟩ := graphs_onto h R
    exact ⟨w,hR⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw⟩

end
end Moore.Reading.Check
