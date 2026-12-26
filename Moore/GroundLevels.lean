import Moore.GroundScale

/-!
# A countably closed hierarchy of ordinal codes

Objects are sequences of ordinals. The name of a nonempty countable
set records an enumeration by interleaving its rows, with a bounded
rank in the first coordinate. Two fixed coordinates separate names
from ordinals. The names supply an injective membership coding, even
for sets of objects which are themselves names.
-/

namespace Moore.Iteration.Ground

open Moore.Traces Set Cardinal
open scoped Classical
noncomputable section

abbrev Object := ℕ → O

def obj (i : O) : Object := fun _ => i
def H (i : O) : Set Object := {x | ∀ n, x n < (τ i).ord}

theorem ord_inj : Function.Injective obj := fun _ _ e => congrFun e 0

theorem nested : Monotone H := by
  intro i j le x hx n
  exact (hx n).trans_le (ord_le_ord.mpr (increasing.monotone le))

theorem ord_mem {i j : O} : obj j ∈ H i ↔ j < (τ i).ord :=
  ⟨fun h => h 0,fun h _ => h⟩

theorem mu_mem (i : O) {j : O} (h : j ≤ Skolem.μ.ord) : obj j ∈ H i :=
  ord_mem.mpr (h.trans_lt (ord_lt_ord.mpr (mu_lt i)))

theorem one_lt (i : O) : 1 < (τ i).ord := by
  rw [lt_ord,Ordinal.card_one]
  exact one_lt_aleph0.trans (aleph0_lt_aleph_one.trans (mu_lt i))

def depth (x : Object) : O := if x 0 < Skolem.μ.ord then x 0 else 0
def stamp (r : ℕ → Object) : O := ⨆ n, Order.succ (depth (r n))

theorem stamp_lt (r : ℕ → Object) : stamp r < Skolem.μ.ord := by
  apply Ordinal.iSup_lt_of_lt_cof
  · rw [mk_nat,isRegular_aleph_one.cof_ord]
    exact aleph0_lt_aleph_one
  intro n
  have lim := isSuccLimit_ord aleph0_lt_aleph_one.le
  apply lim.succ_lt
  unfold depth
  split
  · assumption
  exact lim.pos

def join (r : ℕ → Object) : Object
  | 0 => stamp r
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | n+4 => r (Nat.unpair n).1 (Nat.unpair n).2

def nilName : Object := fun i => if i = 2 then 1 else 0

def name (x : Set Object) : Object :=
  if h : x.Countable ∧ x.Nonempty then
    join (Classical.choose (h.1.exists_eq_range h.2))
  else nilName

/-- Decoding is defined even on junk sequences. -/
def decode (p : Object) : Set Object :=
  if p 3 = 1 then range (fun i n => p (Nat.pair i n + 4)) else ∅

theorem decode_join (r : ℕ → Object) : decode (join r) = range r := by
  simp [decode,join]

theorem decode_name {x : Set Object} (cx : x.Countable) : decode (name x) = x := by
  by_cases h : x.Nonempty
  · rw [name,dite_eq_left (And.intro cx h),decode_join]
    exact (Classical.choose_spec (cx.exists_eq_range h)).symm
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [decode,name,nilName]

theorem name_inj : Function.Injective (fun x : Skolem.Small Object => name x.val) := by
  intro x y e
  apply Subtype.ext
  exact (decode_name x.property).symm.trans ((congrArg decode e).trans (decode_name y.property))

theorem name_ne_obj (x : Set Object) (j : O) : name x ≠ obj j := by
  intro e
  have eq : name x 1 = name x 2 := (congrFun e 1).trans (congrFun e 2).symm
  unfold name at eq
  split at eq
  · simp [join] at eq
  simp [nilName] at eq

theorem depth_lt {x : Set Object} (cx : x.Countable) {y : Object} (hy : y ∈ x) :
    depth y < depth (name x) := by
  let r := Classical.choose (cx.exists_eq_range ⟨y,hy⟩)
  have eq : name x = join r := by rw [name,dite_eq_left (And.intro cx ⟨y,hy⟩)]
  have rank : depth (name x) = stamp r := by rw [eq, depth, join, ite_eq_left (stamp_lt r)]
  have cover : x = range r := Classical.choose_spec (cx.exists_eq_range ⟨y,hy⟩)
  obtain ⟨n,e⟩ := cover.le hy
  rw [rank,← e]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun n => Order.succ (depth (r n))) n)

theorem name_mem {i : O} {x : Set Object} (hx : x ⊆ H i) : name x ∈ H i := by
  have one := one_lt i
  have zero := zero_lt_one.trans one
  unfold name
  split
  · rename_i h
    let r := Classical.choose (h.1.exists_eq_range h.2)
    have all : range r ⊆ H i := (Classical.choose_spec (h.1.exists_eq_range h.2)).ge.trans hx
    change join r ∈ H i
    rintro (_|_|_|_|n)
    · exact (stamp_lt r).trans (ord_lt_ord.mpr (mu_lt i))
    · exact zero
    · exact one
    · exact one
    exact all (mem_range_self _) _
  intro n
  unfold nilName
  split <;> assumption

/-- An enumeration in the small universe. -/
abbrev Codes (i : O) := ℕ → (τ i).ord.ToType

def listH (i : O) (r : Codes i) : Object := fun n => (r n).toOrd.val

theorem exact_range (i : O) : range (listH i) = H i := by
  ext x
  constructor
  · rintro ⟨r,rfl⟩ n
    exact (r n).toOrd.property
  intro hx
  exact ⟨fun n => Ordinal.ToType.mk ⟨x n,hx n⟩,by ext; simp [listH,Ordinal.ToType.toOrd]⟩

theorem codes_size (i : O) : #(Codes i) = τ i ^ ℵ₀ := by
  rw [Codes,mk_arrow,mk_ord_toType,mk_nat,lift_id,lift_id]

theorem countable_codes_small (i : O) : #(Codes i) ^ ℵ₀ < a i := by
  rw [codes_size,← power_mul,aleph0_mul_aleph0]
  exact Order.lt_succ _

end
end Moore.Iteration.Ground


