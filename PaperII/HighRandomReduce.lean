import PaperII.HighRandomRefine

/-! # Reduction to a countable family

For each error budget a finite union is locally close to optimal.
Countable traces put all these finite witnesses inside one ground
countable set on a stronger cone. Its union dominates the entire family,
one member at a time.
-/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}

variable {I : Type} {F : I → Point P → Random.Event X}

theorem close_part (h : ∀ i, Track (F i)) (p : P) (d : 0 < ε) :
    ∃ q ≤ p, ∃ s : Finset I, ∀ i, ∀ᶠ G in generic q, vol (F i G \ part F s G) ≤ ε := by
  obtain ⟨q,l,s,k⟩ := exhaust h p d
  refine ⟨q,l,s,fun i => ?_⟩
  filter_upwards [k (insert i s)] with G w
  have l : part F s G ⊔ F i G ≤ part F (insert i s) G :=
    sup_le (part_mono (Finset.subset_insert ..) _)
      (le_iSup (fun j : ↥(insert i s) => F j.val G) ⟨i,Finset.mem_insert_self ..⟩)
  have b := (vol_mono l).trans w
  rw [vol_sup] at b
  exact le_of_add_le_add_left b

theorem reduce (t : Local.Traces P) (h : ∀ i, Track (F i)) (p : P) :
    ∃ q ≤ p, ∃ s : Set I, s.Countable ∧ ∀ i, ∀ᶠ G in generic q, F i G ≤ ⨆ j : s, F j.val G := by
  let D (n : ℕ) := {u : P | ∃ s : Finset I, ∀ i, ∀ᶠ G in generic u,
    vol (F i G \ part F s G) ≤ 1/(n+1)}
  obtain ⟨q,l,S,c,b⟩ := t ℕ inferInstance D
    (fun _ p => close_part h p (by positivity)) p
  let A := {x : ℕ × S // x.2.val ∈ D x.1}
  have : Countable S := c.to_subtype
  let f (x : A) : Finset I := (show ∃ s : Finset I, ∀ i, ∀ᶠ G in generic x.val.2.val,
    vol (F i G \ part F s G) ≤ 1/(x.val.1+1) from x.property).choose
  let s : Set I := ⋃ x, ↑(f x)
  have k (i : I) (n : ℕ) : ∀ᶠ G in generic q, vol (F i G \ (⨆ j : s, F j.val G)) ≤ 1/(n+1) := by
    apply local_generic
    intro r g
    obtain ⟨u,a,m,v,w,z⟩ := b n r g
    let x : A := ⟨(n,⟨u,a⟩),m⟩
    have y : ∀ᶠ G in generic u, vol (F i G \ part F (f x) G) ≤ 1/(n+1) :=
      (show ∃ t : Finset I, ∀ j, ∀ᶠ G in generic u,
        vol (F j G \ part F t G) ≤ 1/(n+1) from m).choose_spec i
    refine ⟨v,w,?_⟩
    filter_upwards [y.filter_mono (generic_mono z)] with G l
    have a : part F (f x) G ≤ ⨆ j : s, F j.val G :=
      iSup_le fun j => le_iSup (fun o : s => F o.val G)
        ⟨j.val,mem_iUnion.mpr ⟨x,j.property⟩⟩
    exact (vol_mono (sdiff_le_sdiff_left a)).trans l
  refine ⟨q,l,s,countable_iUnion fun x => (f x).countable_toSet,fun i => ?_⟩
  filter_upwards [eventually_countable_forall.mpr (k i)] with G a
  apply vol_iff.mp
  apply le_antisymm _ (vol_nonneg _)
  by_contra! d
  obtain ⟨n,y⟩ := exists_nat_one_div_lt d
  exact y.not_ge (a n)

theorem located_mem (p : P) : Located (fun G => p ∈ G) := by
  apply located_iff.mpr
  intro q
  by_cases k : Compatible q p
  · obtain ⟨r,l,m⟩ := k
    exact ⟨r,l,.inl ((base r).mono fun _ h => h.up h.mem m)⟩
  refine ⟨q,le_rfl,.inr ?_⟩
  filter_upwards [base q] with G b
  intro m
  obtain ⟨r,_,i,l⟩ := b.dir b.mem m
  exact k ⟨r,i,l⟩

namespace Cond
variable {x y : Cond P X}

def view (x : Cond P X) (G : Point P) := if x.stem ∈ G then eval x.event G else ⊥

theorem view_eq (x : Cond P X) (l : p ≤ x.stem) :
    ∀ᶠ G in generic p, x.view G = eval x.event G :=
  (base p).mono fun _ b => ite_eq_left (b.up b.mem l)

theorem seen (x : Cond P X) : Track x.view := by
  intro ε h p
  obtain ⟨q,l,b|b⟩ := located_iff.mp (located_mem x.stem) p
  · obtain ⟨r,k,a,e⟩ := track x.event ε h q
    refine ⟨r,k.trans l,a,?_⟩
    filter_upwards [e,b.filter_mono (generic_mono k)] with G i v
    rwa [view,ite_eq_left v]
  exact ⟨q,l,⊥,b.mono fun G v => by rw [view,ite_eq_right v]; exact Near.refl h _⟩

theorem apart (t : Local.Traces P) (n : Incompatible x y) (p : P) :
    ∀ᶠ G in generic p, x.view G ⊓ y.view G = ⊥ := by
  apply local_generic
  intro q _
  by_cases k : ∃ r ≤ q, r ≤ x.stem ∧ r ≤ y.stem
  · obtain ⟨r,l,g,m⟩ := k
    refine ⟨r,l,?_⟩
    filter_upwards [x.view_eq g,y.view_eq m,disjoint t g m n] with G a b f
    rwa [a,b]
  refine ⟨q,le_rfl,?_⟩
  filter_upwards [base q] with G b
  unfold view
  split_ifs with i j <;> try simp
  obtain ⟨r,o,z,m⟩ := b.dir i j
  obtain ⟨u,_,l,s⟩ := b.dir b.mem o
  exact (k ⟨u,l,s.trans z,s.trans m⟩).elim

end Cond

theorem relative (t : Local.Traces P) (B : Set (Cond P X)) (b : B.Pairwise Incompatible)
    (p : P) : ∃ q ≤ p, ∃ C : Set (Cond P X), C.Countable ∧
      ∀ r ∈ B, Compatible q r.stem → r ∈ C := by
  obtain ⟨q,l,s,c,h⟩ := reduce (F := fun x : B => x.val.view) t (fun x => x.val.seen) p
  have : Countable s := c.to_subtype
  refine ⟨q,l,Subtype.val '' s,c.image _,?_⟩
  rintro r m ⟨x,k,i⟩
  by_contra n
  have a (z : s) := Cond.apart t (b m z.val.property
    (fun e => n ⟨_,z.property,e.symm⟩)) x
  obtain ⟨G,w,v,e,d⟩ := (((h ⟨r,m⟩).filter_mono (generic_mono k)).and
    ((eventually_countable_forall.mpr a).and
    ((r.view_eq i).and (r.pos.filter_mono (generic_mono i))))).exists
  apply d
  rw [← e]
  have u : r.view G ⊓ (⨆ j : s, j.val.val.view G) = ⊥ := by
    rw [inf_iSup_eq]
    exact le_bot_iff.mp (iSup_le fun j => (v j).le)
  exact (inf_eq_left.mpr w).symm.trans u

end
end PaperII.HighRandom
