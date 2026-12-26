import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
The counting step does not require a total decoder. It is enough that an
address read at most one key, each key have few paths and each path give
at most one real. Empty address fibres are allowed.
-/
open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Moore

abbrev Slot := (Ordinal.omega (2 : Ordinal.{0})).ToType
abbrev Address := Slot × Slot × Slot
abbrev Word := ℕ → Bool

theorem address_card : #Address = ℵ_ 2 := by
  have h : #Slot = ℵ_ 2 := by rw [Slot, mk_toType, card_omega]
  have sq := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph (2 : Ordinal.{0}))
  simp only [Address, mk_prod, Cardinal.lift_id, h, sq]

theorem word_card : #Word = 𝔠 := by
  simp only [Word, mk_arrow, Cardinal.lift_id, mk_bool, mk_nat, Cardinal.continuum]

theorem count_output {Key : Type} {Path : Key → Type}
    (read : Address → Key → Prop) (output : (a : Key) → Path a → Word → Prop)
    (single : ∀ {i a b}, read i a → read i b → a = b)
    (few : ∀ a, #(Path a) ≤ ℵ₁)
    (functional : ∀ {a} {p : Path a} {r s}, output a p r → output a p s → r = s)
    (covers : ∀ r, ∃ i a, read i a ∧ ∃ p, output a p r) :
    𝔠 ≤ ℵ_ (2 : Ordinal.{0}) := by
  classical
  have upper : ℵ₁ ≤ #(Ordinal.omega (2 : Ordinal.{0})).ToType := by
    rw [mk_toType, card_omega]
    exact Cardinal.aleph_le_aleph.mpr (by exact one_le_two)
  have enc : ∀ a, Nonempty (Path a ↪ Slot) :=
    fun a => (Cardinal.le_def _ _).mp ((few a).trans upper)
  let e (a) := Classical.choice (enc a)
  choose ix key h using covers
  have good (r) := (h r).1
  choose p readout using fun r => (h r).2
  let f (r : Word) : Address × Slot := (ix r, e (key r) (p r))
  have inj : Function.Injective f := by
    intro r s hrs
    have hi : ix r = ix s := congrArg Prod.fst hrs
    have hk : key r = key s := single (hi ▸ good r : read (ix s) (key r)) (good s)
    have hp : e (key r) (p r) = e (key s) (p s) := congrArg Prod.snd hrs
    have same {a b} (pa : Path a) (pb : Path b) (hab : a = b)
        (he : e a pa = e b pb) (hr : output a pa r) (hs : output b pb s) : r = s := by
      subst b
      have eq := (e a).injective he
      subst pb
      exact functional hr hs
    exact same _ _ hk hp (readout r) (readout s)
  have bound := Cardinal.mk_le_of_injective inj
  rw [word_card, mk_prod, Cardinal.lift_id, Cardinal.lift_id, address_card, Slot, mk_toType, card_omega,
    mul_eq_self (aleph0_le_aleph _)] at bound
  exact bound
end Moore
