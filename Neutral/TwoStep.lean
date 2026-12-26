import Neutral.Omega

/-! The full two-step order for a list step. The second component is
an arbitrary Boolean name for a fragment. Its values need be total,
unique and allowed only below the base. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open Continuum.Value (some_at)
noncomputable section
variable {P : Type} [Preorder P]

structure Full (N : Input P) where
  base : P
  name : Part → Value P
  total : (⨆ s, name s).atCond base
  single : ∀ q ≤ base, ∀ s t, (name s).atCond q → (name t).atCond q → s = t
  sound : ∀ q ≤ base, ∀ s, (name s).atCond q → Allows N q s

variable {N : Input P}

instance : Preorder (Full N) where
  le x y := x.base ≤ y.base ∧ ∀ q ≤ x.base, ∀ s t,
    (x.name s).atCond q → (y.name t).atCond q → s ≤ t
  le_refl x := ⟨le_rfl,fun q l s t a b => (x.single q l s t a b).le⟩
  le_trans x y z a b := by
    refine ⟨a.1.trans b.1,?_⟩
    intro q l s t u v
    obtain ⟨r,k,i,w⟩ := (some_at ..).mp y.total q (l.trans a.1)
    exact (a.2 r (k.trans l) s i (Value.down _ k u) w).trans
      (b.2 r (k.trans (l.trans a.1)) i t w (Value.down _ k v))

def pack (x : Pair N) : Full N where
  base := x.base
  name s := Value.const _ (x.data = s)
  total := (some_at ..).mpr fun q _ => ⟨q,le_rfl,x.data,rfl⟩
  single _ _ _ _ a b := Eq.trans (Eq.symm a) b
  sound _ k _ a := (show x.data = _ from a) ▸ lower N x.yes k

theorem pack_le {x y : Pair N} : pack x ≤ pack y ↔ x ≤ y := by
  refine ⟨fun l => ⟨l.1,l.2 x.base le_rfl _ _ rfl rfl⟩,fun l => ⟨l.1,?_⟩⟩
  intro q k s t a b
  change x.data = s at a
  change y.data = t at b
  exact a ▸ b ▸ l.2

theorem belowName (y : Full N) (p : P) (k : p ≤ y.base) (s : Part) (a : (y.name s).atCond p) :
    pack (N := N) ⟨p,s,y.sound p k s a⟩ ≤ y := by
  refine ⟨k,?_⟩
  intro r b u t f g
  exact ((show s = u from f).symm.trans
    (y.single r (b.trans k) _ _ (Value.down _ b a) g)).le

theorem reduce (y : Full N) : ∃ x, pack x ≤ y := by
  obtain ⟨p,k,s,a⟩ := (some_at ..).mp y.total y.base le_rfl
  exact ⟨_,belowName y _ k _ a⟩

def preimage (D : Set (Full N)) : Set (Pair N) := {x | ∃ y ∈ D, pack x ≤ y}

theorem dense_preimage {D : Set (Full N)} (e : Dense D) : Dense (preimage D) := by
  intro x
  obtain ⟨y,l,m⟩ := e (pack x)
  obtain ⟨z,k⟩ := reduce y
  exact ⟨z,pack_le.mp (k.trans l),y,m,k⟩

def decideName (y : Full N) : Set P :=
  {p | ¬ Compatible p y.base ∨ ∃ x, x.base = p ∧ pack x ≤ y}

theorem dense_decide (y : Full N) : Dense (decideName y) := by
  intro p
  by_cases e : Compatible p y.base
  · obtain ⟨q,k,l⟩ := e
    obtain ⟨r,m,s,a⟩ := (some_at ..).mp y.total q l
    exact ⟨r,m.trans k,.inr ⟨_,rfl,belowName y _ (m.trans l) _ a⟩⟩
  exact ⟨p,le_rfl,.inl e⟩

end
end Neutral.ListStep.Prefix
