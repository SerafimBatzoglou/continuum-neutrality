import PaperII.HighRandomAlgebra
import Neutral.LongFrame

/-! # Chain condition and countable traces in the full order -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral Cardinal Moore.Iteration
variable {θ τ : Cardinal.{0}} (t : Local.Traces P)


def series (B : Set (Cond P X)) (p : P) := {x ∈ B | Compatible p x.stem}

def good (B : Set (Cond P X)) := {p | (series B p).Countable}

include t in
theorem good_dense {B : Set (Cond P X)} (b : B.Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, q ∈ good B := by
  obtain ⟨q,l,S,c,h⟩ := relative t B b p
  exact ⟨q,l,c.mono fun _ r => h _ r.1 r.2⟩

include t in
theorem chain (X : Type) (big : ℵ₀ < θ) (cc : ChainCondition θ P) :
    ChainCondition θ (Cond P X) := by
  intro f
  by_contra! n
  have i : Function.Injective f := by
    intro x y e
    by_contra k
    exact n x y k ⟨_,le_rfl,e.le⟩
  have b : (range f).Pairwise Incompatible := by
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ h
    exact n j k (fun e => h (congrArg _ e))
  obtain ⟨B,k,a,d⟩ := antichain (good (range f))
  let C (p : B) := series (range f) p.val
  have l : range f ⊆ ⋃ p, C p := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨q,h,v⟩ := good_dense t b (f j).stem
    obtain ⟨p,m,r,g,u⟩ := d q v
    exact mem_iUnion.mpr ⟨⟨p,m⟩,mem_range_self _,r,u,g.trans h⟩
  have s (p : B) : #(C p) ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr (k p.property)
  have small := (mk_le_mk_of_subset l).trans_lt ((mk_iUnion_le C).trans_lt
    (mul_lt_of_lt big.le (antichain_small cc a) ((ciSup_le' s).trans_lt big)))
  rw [← mk_congr (Equiv.ofInjective f i),mk_ord_toType] at small
  exact lt_irrefl _ small

include t in
theorem traces (X : Type) : Local.Traces (Cond P X) := by
  intro J c D d p
  choose B sub a cover using fun j => antichain (D j)
  obtain ⟨q,l,S,v,b⟩ := t J c (fun j => good (B j)) (fun j => good_dense t (a j)) p.stem
  let A (j : J) := ⋃ r ∈ S ∩ good (B j), series (B j) r
  have cnt (j) : (A j).Countable := (v.mono inter_subset_left).biUnion fun _ h => h.2
  refine ⟨p.shift l,Cond.shift_le l,⋃ j, A j,countable_iUnion cnt,?_⟩
  intro j r k
  obtain ⟨w,s,g,u,z,h⟩ := b j r.stem k.1
  obtain ⟨y,o,i⟩ := d j (r.shift z)
  obtain ⟨x,m,e,f,a'⟩ := cover j y i
  have lt := (Cond.stem_le f).trans (Cond.stem_le o)
  have e' : Compatible w x.stem := ⟨e.stem,lt.trans h,Cond.stem_le a'⟩
  exact ⟨x,mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨w,⟨s,g⟩,m,e'⟩⟩,sub j m,
    e,f.trans (o.trans (Cond.shift_le z)),a'⟩

include t in
theorem frame (X : Type) (h : θ.IsInaccessible) (fr : CHDom.Frame P θ) :
    CHDom.Frame (Cond P X) θ := by
  have cc := chain t X h.aleph0_lt fr.chain
  have a : StationaryName.RegularIn ℵ₁ (Cond P X) := by
    intro α l p f tot one co
    have cf := aleph0_lt_aleph_one.trans_eq (isRegular_aleph_one.cof_ord.symm)
    apply Target.trace_lower (traces t X) cf α l f p ⟨tot,one⟩
    intro x q k
    obtain ⟨r,m,i,g⟩ := (Value.some_at ..).mp (co x) q k
    obtain ⟨s,v,y,b⟩ := (Value.some_at ..).mp g r le_rfl
    exact ⟨s,v.trans m,i,y.val,y.property,b⟩
  have b := reg_of_cc h.isRegular h.aleph0_lt le_rfl cc
  exact ⟨cc,fr.second.larger,preserved_of_regular a,a,preserved_of_regular b,b,
    fun β u v => carry_surj Cond.proj (fr.second.collapse β u v)⟩

end
end PaperII.HighRandom
