import Neutral.CHRun
/-! Global list names. A name valid only below a base condition can be
totalized by using the empty list fragment off the base. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]
open Value (some_at)

theorem minIndex (j : I) : zeroPart.top ≤ j := by
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  change (Check.index 0).toOrd.val ≤ j.toOrd.val
  rw [Check.index_val (Ordinal.omega_pos _)]
  exact bot_le

theorem emptyAllowed (N : Input P) (p) : Allows N p zeroPart := by
  intro j l h
  obtain ⟨i,lt⟩ := (Check.limit_iff.mpr h).1
  exact ((minIndex i).not_gt (lt.trans_le l)).elim

structure Global (N : Input P) where
  name : Part → Value P
  total : ∀ p, (⨆ s, name s).atCond p
  single : ∀ p s t, (name s).atCond p → (name t).atCond p → s = t
  sound : ∀ p s, (name s).atCond p → Allows N p s

namespace Global
variable {N : Input P}

def localize (x : Global N) (p : P) : Full N where
  base := p
  name := x.name
  total := x.total p
  single q _ := x.single q
  sound q _ := x.sound q

def weakest (N : Input P) : Global N where
  name t := Value.const _ (zeroPart = t)
  total _ := (some_at ..).mpr fun q _ => ⟨q,le_rfl,_,rfl⟩
  single _ _ _ a b := Eq.trans (Eq.symm a) b
  sound p t e := (show zeroPart = t from e) ▸ emptyAllowed N p

def atBase (x : Full N) (s : Part) (p : P) :=
  (p ≤ x.base ∧ (x.name s).atCond p) ∨ (¬ Compatible p x.base ∧ zeroPart = s)

theorem below {x : Full N} {s} {p q : P} (a : atBase x s p) (l : q ≤ p) : atBase x s q := by
  rcases a with ⟨b,c⟩|⟨b,c⟩
  · exact .inl ⟨l.trans b,Value.down _ l c⟩
  exact .inr ⟨fun ⟨r,h,k⟩ => b ⟨r,h.trans l,k⟩,c⟩

theorem agree {x : Full N} {s t} {p : P} (a : atBase x s p) (b : atBase x t p) : s = t := by
  rcases a with ⟨k,d⟩|⟨k,d⟩ <;> rcases b with ⟨l,e⟩|⟨l,e⟩
  · exact x.single p k s t d e
  · exact (l ⟨p,le_rfl,k⟩).elim
  · exact (k ⟨p,le_rfl,l⟩).elim
  exact d.symm.trans e

def complete (x : Full N) : Global N where
  name t := Value.close (atBase x t)
  total p := by
    apply (some_at ..).mpr
    intro q k
    by_cases a : Compatible q x.base
    · obtain ⟨r,d,e⟩ := a
      obtain ⟨s,b,t,u⟩ := (some_at ..).mp x.total r e
      exact ⟨s,b.trans d,t,fun w l => ⟨w,le_rfl,.inl ⟨l.trans (b.trans e),Value.down _ l u⟩⟩⟩
    exact ⟨q,le_rfl,zeroPart,fun r l =>
      ⟨r,le_rfl,below (x := x) (.inr ⟨a,rfl⟩) l⟩⟩
  single p s t a b := by
    obtain ⟨q,l,d⟩ := a p le_rfl
    obtain ⟨r,k,e⟩ := b q l
    exact agree (below d k) e
  sound p t a := by
    intro d l h q k y g
    obtain ⟨r,b,v⟩ := a q k
    have z : Allows N r t := by
      rcases v with ⟨u,w⟩|⟨_,rfl⟩
      · exact x.sound _ u _ w
      exact emptyAllowed N r
    exact z d l h r le_rfl y (N.down b g)

theorem matchBase (x : Full N) {q} (l : q ≤ x.base) (s) :
    ((complete x).name s).atCond q ↔ (x.name s).atCond q := by
  constructor
  · intro h
    apply Value.regular
    intro r k
    obtain ⟨p,b,m⟩ := h r k
    exact ⟨p,b,(m.resolve_right fun a => a.1 ⟨p,le_rfl,b.trans (k.trans l)⟩).2⟩
  exact fun h r k => ⟨r,le_rfl,.inl ⟨k.trans l,Value.down _ k h⟩⟩

end Global
end
end Neutral.CH
