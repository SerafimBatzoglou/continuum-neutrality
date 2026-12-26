import PaperII.CHSecondTask

/-! # Mixing finite-word approximations over the prefix -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

def refines (x y : Option Part) : Prop :=
  ∀ t, y = some t → ∃ s, x = some s ∧ s ≤ t

namespace Task
variable (T : Task P)

def active : Option Part → Value P
  | none => ⊥
  | some s => T.valid s

def system : Mix.System P (Option Part) where
  le x y := (T.active y)ᶜ ⊔ (T.active x ⊓ Value.const P (refines x y))
  top := none
  high _ _ := (Value.imp_at ..).mpr fun _ _ h => False.elim h
  refl _ _ := (Value.imp_at ..).mpr fun _ _ h => ⟨h,fun t e => ⟨t,e,le_rfl⟩⟩
  trans x y z _ h k := by
    apply (Value.imp_at ..).mpr
    intro q l az
    obtain ⟨ay,ry⟩ := (Value.imp_at ..).mp k q l az
    obtain ⟨ax,rx⟩ := (Value.imp_at ..).mp h q l ay
    refine ⟨ax,?_⟩
    change refines x z
    intro t e
    obtain ⟨u,v,g⟩ := (show refines y z from ry) t e
    obtain ⟨s,r,k⟩ := (show refines x y from rx) u v
    exact ⟨s,r,k.trans g⟩

theorem le_at (x y : Option Part) (p : P) :
    (T.system.le x y).atCond p ↔
    ∀ q ≤ p, (T.active y).atCond q → (T.active x).atCond q ∧ refines x y :=
  Value.imp_at ..


theorem parts {x : Option Part} (h : (T.system.le x (some s)).atCond p)
    (a : (T.valid s).atCond p) : ∃ t ≤ s, x = some t ∧ (T.valid t).atCond p := by
  obtain ⟨d,b⟩ := (T.le_at ..).mp h p le_rfl a
  obtain ⟨t,rfl,k⟩ := b s rfl
  exact ⟨t,k,rfl,d⟩

theorem lower (l : t ≤ s) (a : (T.valid t).atCond p) :
    (T.system.le (some t) (some s)).atCond p :=
  (T.le_at ..).mpr fun _ d _ =>
    ⟨Value.down _ d a,fun _ e => ⟨t,rfl,Option.some.inj e ▸ l⟩⟩

theorem normalize (x : Option Part) (p : P) :
    ∃ q ≤ p, ∃ s, (T.valid s).atCond q ∧ (T.system.le (some s) x).atCond q := by
  obtain ⟨q,l,a|a⟩ := Value.casesAt (T.active x) p
  · cases x with
    | none => exact False.elim a
    | some s => exact ⟨q,l,s,a,T.system.refl _ q⟩
  exact ⟨q,l,zeroPart,T.zero _,(T.le_at ..).mpr fun r m b => (a r m b).elim⟩

theorem count : #Part ≤ (𝔠 : Cardinal.{0}) := by
  let f (s : Part) : Σ i : I, Iio i → Piece := ⟨s.top,s.value⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨rfl,t⟩ := Sigma.mk.inj e
    have z : x = y := eq_of_heq t
    rw [z]
  apply (mk_le_of_injective inj).trans
  have sm (i : I) : #(Iio i → Piece) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,← aleph0_power_aleph0]
    exact (power_le_power_right (mk_le_aleph0_iff.mpr inferInstance)).trans
      (power_le_power_left aleph0_ne_zero
        (mk_le_aleph0_iff.mpr (Branches.initial_countable _).to_subtype))
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => 𝔠) sm).trans
  rw [sum_const,lift_id,lift_id,Branches.level_card]
  exact (mul_le_mul' aleph_one_le_continuum le_rfl).trans_eq (mul_eq_self aleph0_le_continuum)


theorem code (room : 2 ^ (max #P 𝔠) ≤ #E) : Nonempty (Mix.Coding T.system E) := by
  apply Mix.code
  rw [mk_set,mk_prod,lift_id,lift_id,mk_option]
  apply (power_le_power_left two_ne_zero _).trans room
  exact mul_le_of_le (aleph0_le_continuum.trans (le_max_right ..)) (le_max_left ..)
    ((add_le_of_le aleph0_le_continuum count (one_le_aleph0.trans aleph0_le_continuum)).trans
      (le_max_right ..))

variable {T} (e : Mix.Coding T.system E)

def proj : @CH.Cut P (P × Option E) _ e.order := by
  let _ := e.order
  exact {
    send p := (p,none)
    proj := Prod.fst
    left _ := rfl
    mono _ _ l := l.1
    le _ _ := ⟨fun a => a.1,fun a => e.law.empty a⟩
    lift x q l := ⟨(q,x.2),e.law.same l _,rfl⟩ }

def pure (s : Part) := (e.full (Mix.Name.pure (some s))).choose

theorem pure_eq (s : Part) : e.name (pure e s) = Mix.Name.pure (some s) :=
  (e.full _).choose_spec

def pair (e : Mix.Coding T.system E) (p : P) (s : Part) : P × Option E := (p,pure e s)

theorem pure_le {x : P × Option E} (l : p ≤ x.1) {y : Option Part}
    (h : ((e.name x.2).val y).atCond p) (b : (T.system.le (some s) y).atCond p) :
    e.order.le (pair e p s) x := by
  refine ⟨l,?_⟩
  intro q d a c u v
  rw [show (pair e p s).2 = pure e s from rfl,pure_eq] at u
  obtain rfl := (show some s = a from u)
  obtain rfl := (e.name x.2).single q y c (Value.down _ d h) v
  exact Value.down _ d b

theorem pair_le (h : (T.valid t).atCond q) (l : q ≤ p) (k : t ≤ s) :
    e.order.le (pair e q t) (pair e p s) :=
  pure_le e l (by rw [show (pair e p s).2 = pure e s from rfl,pure_eq]; exact rfl)
    (T.lower k h)

theorem pair_inv (h : (T.valid s).atCond p)
    (l : e.order.le (pair e q t) (pair e p s)) : t ≤ s := by
  have a : ((e.name (pure e t)).val (some t)).atCond q := by rw [pure_eq]; exact rfl
  have b : ((e.name (pure e s)).val (some s)).atCond q := by rw [pure_eq]; exact rfl
  obtain ⟨u,g,k,_⟩ := T.parts (l.2 q le_rfl _ _ a b) (Value.down _ l.1 h)
  cases Option.some.inj k
  exact g

theorem pairs (x : P × Option E) :
    ∃ q ≤ x.1, ∃ s, (T.valid s).atCond q ∧ e.order.le (pair e q s) x := by
  obtain ⟨p,l,y,m⟩ := (e.name x.2).total x.1
  obtain ⟨q,d,s,b,k⟩ := T.normalize y p
  exact ⟨q,d.trans l,s,b,pure_le e (d.trans l) (Value.down _ d m) k⟩

theorem dense (tot : Total P) (x : P × Option E) (δ : I) :
    ∃ q ≤ x.1, ∃ s : Part, δ < s.top ∧ (T.valid s).atCond q ∧ e.order.le (pair e q s) x := by
  obtain ⟨p,l,t,b,k⟩ := pairs e x
  obtain ⟨q,d,s,v,g,a⟩ := T.length tot b (max t.top (Tower.next δ)) (le_max_left ..)
  have gt : δ < s.top := g.symm ▸ (Tower.next_high _).trans_le (le_max_right ..)
  exact ⟨q,d.trans l,s,gt,a,e.order.le_trans _ _ _ (pair_le e a d v) k⟩

end Task

end
end PaperII.CHSecond
