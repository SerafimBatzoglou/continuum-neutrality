import Neutral.BackName
/-! A single cardinal below θ bounds the size of every renamed
version of a strict name, independently of the ambient order. -/
namespace Neutral.Long
open Moore Continuum Cardinal Set SmallName Internal
open scoped Flypitch bSet Classical
noncomputable section
variable {θ : K} {P R : Type}

def width : SmallName θ P → K
  | .node I _ _ t => max (max ℵ₀ #I) (⨆ i, width (t i))

theorem width_lt (h : θ.IsInaccessible) (t : SmallName θ P) (n : Narrow t) :
    width t < θ := by
  induction t with
  | node I k u x ih =>
    rw [Narrow] at n
    rw [width]
    exact max_lt (max_lt h.aleph0_lt n.1)
      (iSup_lt_of_lt_cof_ord (n.1.trans_le h.le_cof_ord) fun i => ih i (n.2 i))

theorem packed [Preorder R] [Nonempty R] (h : θ.IsInaccessible) (t : SmallName θ P)
    (n : Narrow t) (f : P → R) {ρ : K} (l : width t ≤ ρ) :
    Packed ρ (SmallName.map f t).interpretation := by
  induction t with
  | node I k u x ih =>
    rw [Narrow] at n
    rw [width] at l
    obtain ⟨v,r⟩ := max_le_iff.mp l
    obtain ⟨a,b⟩ := max_le_iff.mp v
    rw [SmallName.map,interpretation]
    refine Packed.of_members a ?_ ?_
    · exact b
    intro i
    have z : BddAbove (range fun j => width (x j)) :=
      ⟨θ,by rintro _ ⟨j,rfl⟩; exact (width_lt h _ (n.2 j)).le⟩
    exact ih i (n.2 i) ((le_ciSup z i).trans r)

theorem within [Preorder R] [Nonempty R] {ρ : K}
    (u : Iteration.Surjects R (Index ℵ₁) (Index ρ)) {x : Obj R} (a : Packed ρ x) (p : R) :
    (PsiBool.inside x).atCond p := by
  obtain ⟨I,k,g,c,i,rfl⟩ := a
  obtain ⟨f,h⟩ := u
  obtain ⟨e⟩ : Nonempty (I ↪ Index ρ) := (le_def _ _).mp (k.trans_eq (mk_ord_toType _).symm)
  let z : Preparation.Batch.Hits R ℵ₁ I :=
    ⟨fun j x => f j (e x),fun j x y q a b => e.injective ((h q).2.1 j _ _ a b),
      fun x q => (Value.some_at ..).mp ((h q).2.2 (e x)) q le_rfl⟩
  refine (Internal.small_iff ..).mpr ?_
  intro r _
  exact ⟨r,le_rfl,_,_,family_entry g i r,closed_transitive g c r,z.covers g r⟩

variable {L : Book θ} {a : Logic.Claim}

def Ready (a : Logic.Claim) {P : Type} [Preorder P] [Nonempty P]
    (u : Option a.U → SmallName θ P) :=
  ∀ k p, (PsiBool.inside (u k).interpretation).atCond p

theorem late_enough (h : θ.IsInaccessible) (x : Question θ a (Whole L)) :
    ∃ i : Stage θ, ∀ j ≥ i, available j (scope x) ∧ ∀ W : Run L, W.Valid → W.Drops →
      @Ready θ a (Past L j) (W.before j) _ (front x j) := by
  obtain ⟨b,k⟩ := bounded h (scoped_size h x)
  let f := fun i => width (tuple x i)
  let ρ := max ℵ₀ (⨆ i, f i)
  have small (i) : f i < θ := width_lt h _ (x i).property
  have l : ρ < θ := max_lt h.aleph0_lt
    (iSup_lt_of_lt_cof_ord ((mk_lt_aleph0.trans h.aleph0_lt).trans_le h.le_cof_ord) small)
  let t : Stage θ := Ordinal.ToType.mk ⟨ρ.ord,ord_lt_ord.mpr l⟩
  let z : Stage θ := Ordinal.ToType.mk ⟨Order.succ ρ.ord,
    (isSuccLimit_ord h.aleph0_lt.le).succ_lt (ord_lt_ord.mpr l)⟩
  have tz : t < z := Ordinal.ToType.mk.lt_iff_lt.mpr (Order.lt_succ ρ.ord)
  refine ⟨max b z,fun j g => ⟨fun p m i r => (k p m r).trans_le ((le_max_left _ _).trans g),?_⟩⟩
  intro W v d
  let _ := W.before j
  have e : t.toOrd.val = ρ.ord := by simp [t,Ordinal.ToType.toOrd]
  have y := Run.earlier v d (tz.trans_le ((le_max_right _ _).trans g))
    (show 0 < t.toOrd.val from by
      rw [e,lt_ord]
      exact (show (0 : Ordinal.{0}).card < ℵ₀ by simpa using (aleph0_pos : (0 : K) < ℵ₀)).trans_le (le_max_left _ _))
  rw [e] at y
  have bd : BddAbove (range f) := ⟨θ,by rintro _ ⟨i,rfl⟩; exact (small i).le⟩
  exact fun i => within (ρ := ρ) y (packed h _ (x i).property _
    ((le_ciSup bd i).trans (le_max_right _ _)))

end
end Neutral.Long
