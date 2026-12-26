import Moore.Exact
import Continuum.Packing

/-!
One fixed implementation of the lookup functions. The six-coordinate
rank is computed on the entire product, first by maximum and then
lexicographically, including tuples which encode no field.
-/
namespace Moore
noncomputable section
open Cardinal Ordinal Branches Set
open Continuum (Mu)

namespace Tuple

def mu : Mu ≃ Level := Equiv.cast (congrArg Ordinal.ToType (ord_aleph 1))

theorem inf : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ := aleph0_lt_aleph_one.le

def nat : ℕ ↪ Mu := Continuum.Packing.nat inf
def bit : Bool ↪ Mu := Continuum.Packing.bit inf

abbrev Six := Mu × Mu × Mu × Mu × Mu × Mu
def block : Continuum.Packing.Block ℵ₁ Six :=
  let O := Continuum.Packing.coord inf
  O.pair (O.pair (O.pair (O.pair (O.pair O))))

def rank : Six ↪ Level := block.rank.trans mu.toEmbedding

theorem certificate (v : Six) (i : Level) :
    rank v = i ↔ Nonempty (Subrel block.earlier (fun y => block.earlier y v) ≃r
      (LT.lt : (Continuum.Index.rank (mu.symm i)).ToType → _ → Prop)) := by
  rw [← block.rank_certificate]
  change mu (block.rank v) = i ↔ _
  rw [← mu.eq_symm_apply]
  exact Continuum.Index.rank_inj.eq_iff.symm

inductive Field
  | domain (s : Level)
  | order (s t : Level)
  | stored (s : Level) (n : ℕ) (d : Bool) (v : Level)
  | edge (s : Level) (n : ℕ) (d : Bool) (v w : Level)

def fields : Field → Six
  | .domain s => (nat 0,mu.symm s,nat 0,nat 0,nat 0,nat 0)
  | .order s t => (nat 1,mu.symm s,mu.symm t,nat 0,nat 0,nat 0)
  | .stored s n d v => (nat 2,mu.symm s,nat n,bit d,mu.symm v,nat 0)
  | .edge s n d v w => (nat 3,mu.symm s,nat n,bit d,mu.symm v,mu.symm w)

theorem fields_injective : Function.Injective fields := by
  intro a b
  cases a <;> cases b <;>
    simp [fields,nat.injective.eq_iff,bit.injective.eq_iff,mu.symm.injective.eq_iff]

def position : Field ↪ Level := (⟨fields,fields_injective⟩ : Field ↪ Six).trans rank

def tables : Indexing where
  domain s := position (.domain s)
  order s t := position (.order s t)
  stored s n d v := position (.stored s n d v)
  edge s n d v w := position (.edge s n d v w)

def pack (F : Field → Prop) : Key := position '' {x | F x}

@[simp] theorem mem_pack (F : Field → Prop) (x : Field) :
    position x ∈ pack F ↔ F x := position.injective.mem_set_image
end Tuple

def FixedPsi := Psi Tuple.tables

theorem exact_fixed (p : Phi) (s : FixedPsi) : Cardinal.continuum.{0} = ℵ_ 2 :=
  exact_continuum p s

end
end Moore
