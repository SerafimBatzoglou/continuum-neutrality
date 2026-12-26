import Moore.GroundLevels
import Moore.HullCardinals

/-!
# Concrete ground frame and small levels

The ambient objects, ordinal and countable set coding, height, cut
comparisons and legal shapes are fixed here. Prefix-dependent test and
block interpretations remain separate.
-/

namespace Moore.Iteration.Ground

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section

def triple (i : O) (d : Fin 3) : K := if d = 0 then a i else if d = 1 then b i else c i

def cut (k : O) (d : Fin 3) : K :=
  if h : ∃ i, Order.succ i = k then triple (Classical.choose h) d else Skolem.μ

theorem cut_succ (i : O) (d : Fin 3) : cut (Order.succ i) d = triple i d := by
  have h : ∃ j, Order.succ j = Order.succ i := ⟨i,rfl⟩
  rw [cut,dite_eq_left h,Order.succ_injective (Classical.choose_spec h)]

theorem cut_first (i : O) : cut (Order.succ i) 0 = a i := by rw [cut_succ]; rfl
theorem cut_second (i : O) : cut (Order.succ i) 1 = b i := by rw [cut_succ]; rfl
theorem cut_last (i : O) : cut (Order.succ i) 2 = c i := by rw [cut_succ]; rfl

theorem cut_regular (k : O) (d : Fin 3) : (cut k d).IsRegular := by
  unfold cut
  split
  · unfold triple
    split
    · exact regular_a _
    split
    · exact regular_b _
    exact regular_c _
  exact isRegular_aleph_one

theorem cut_large (k : O) (d : Fin 3) : ℵ₀ < cut k d := by
  unfold cut
  split
  · rename_i h
    let i := Classical.choose h
    have lt := (aleph0_lt_aleph_one.trans (mu_lt i)).trans (τ_lt_a i)
    unfold triple
    split
    · exact lt
    split
    · exact lt.trans (a_lt_b i)
    exact lt.trans ((a_lt_b i).trans (b_lt_c i))
  exact aleph0_lt_aleph_one

theorem cut_lt (k : O) (d : Fin 3) : cut k d < τ k := by
  by_cases h : ∃ i, Order.succ i = k
  · obtain ⟨i,rfl⟩ := h
    rw [cut_succ]
    have lt := c_lt_τ (Order.lt_succ i)
    unfold triple
    split
    · exact (a_lt_b i).trans ((b_lt_c i).trans lt)
    split
    · exact (b_lt_c i).trans lt
    exact lt
  rw [cut,dite_eq_right h]
  exact mu_lt _

def supRank (κ : K) (x : Set Object) : O :=
  sSup (Order.succ '' {d : O | d < κ.ord ∧ obj d ∈ x})

theorem restrict_mu (i : O) (x : Set Object) :
    supRank Skolem.μ (x ∩ H i) = supRank Skolem.μ x := by
  have eq : {d : O | d < Skolem.μ.ord ∧ obj d ∈ x ∩ H i} =
      {d : O | d < Skolem.μ.ord ∧ obj d ∈ x} :=
    Set.ext (fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mu_mem i h.1.le⟩⟩)
  unfold supRank
  rw [eq]

def frame : Frame Object where
  obj := obj
  ord_inj := ord_inj
  name := name
  H := H
  nested := nested
  code_small := fun _ sub => name_mem sub
  ord_lt := fun {_ h} lt => ord_mem.mpr (lt.trans (above h))
  height := supRank Skolem.μ
  height_restrict := fun {i} _ x => restrict_mu i x
  bound k d := supRank (cut k d)

universe v w z
variable {L : Type v} {W : Type w} {B : Type z} [PartialOrder B] [OrderTop B]

/-- The data that actually depend on the chosen iterands. -/
structure Interpretation (L : Type v) (W : Type w) (B : Type z)
    [PartialOrder B] [OrderTop B] where
  admits : O → W → Plan Object L → Prop
  named : O → L → Prop
  read : O → W → L → Set Object → Set Object → Prop
  allowed : O → W → Option L → Prop
  block : O → W → Option L → B
  blankOk : ∀ k w, allowed k w none
  blankTop : ∀ k w, block k w none = ⊤

namespace Interpretation
variable (P : Interpretation L W B)

def language : Language Object L W B where
  toFrame := frame
  shape := Skolem.Node frame cut
  admits := P.admits
  named := P.named
  read := P.read
  allowed := P.allowed
  block := P.block
  blankOk := P.blankOk
  blankTop := P.blankTop

def geometry : Skolem.Geometry P.language where
  coding := name_inj
  cut := cut
  reg := cut_regular
  large := cut_large
  ambient := fun k i _ h => ord_mem.mpr (h.trans_lt (ord_lt_ord.mpr (cut_lt k i)))
  height := fun _ _ => rfl
  bound := fun _ _ _ _ => rfl
  legal := fun _ _ h => h
  small := fun _ _ h => h.small

theorem smallLevel (i : O) : SmallLevel P.language i (a i) :=
  ⟨regular_a i,(aleph0_lt_aleph_one.trans (mu_lt i)).trans (τ_lt_a i),
    (above i).trans (ord_lt_ord.mpr (τ_lt_a i)),
    Codes i,listH i,(exact_range i).ge,countable_codes_small i⟩

theorem small {θ : K} (h : Prepared θ) (i : O) (lt : i < θ.ord) :
    a i < θ ∧ SmallLevel P.language i (a i) :=
  ⟨h.a_lt i lt,P.smallLevel i⟩

end Interpretation

end
end Moore.Iteration.Ground
