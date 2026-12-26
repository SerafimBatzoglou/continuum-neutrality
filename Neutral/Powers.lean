import Neutral.Traces
import Moore.CommonUnit

/-! Countable powers after proper or countably closed preparation.
A graph-name is matched locally, using a countable set of pairs in each
column even when the full range has cofinality ω₁. -/
namespace Neutral.Target
open Cardinal Set Continuum Value SmallName SmallName.Internal Preparation.Batch
open scoped Flypitch bSet Classical
open Moore Moore.Iteration.Ground
noncomputable section

variable {P I X : Type} [Preorder P] {κ : Cardinal.{0}}

theorem closed_traces (cl : ShortClosed ℵ₁ P) : Local.Traces P := by
  intro J cnt D dense p
  obtain ⟨q,l,h⟩ := together ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩ cl
    ((mk_le_aleph0_iff.mpr cnt).trans_lt aleph0_lt_aleph_one) p
    (fun j r => ∃ d ∈ D j, r ≤ d) (by
      intro j r _
      obtain ⟨s,k,m⟩ := dense j r
      exact ⟨s,k,s,m,le_rfl⟩) (by
      rintro j r t k ⟨s,m,a⟩
      exact ⟨s,m,k.trans a⟩)
  choose d m above using h
  exact ⟨q,l,range d,countable_range _,fun j r k =>
    ⟨d j,mem_range_self _,m j,r,le_rfl,k.trans (above j)⟩⟩

def OmegaList (P : Type) [Preorder P] (κ : Cardinal.{0}) : Prop :=
  ∃ Z : Type, #Z ≤ κ ∧ ∃ G : Z → Index ℵ₀ → Index κ → Value P,
    ∀ (f : Index ℵ₀ → Index κ → Value P) (p : P), FunctionAt f p →
      ∃ q ≤ p, ∃ z, ∀ i x, ∀ r ≤ q, (G z i x).atCond r ↔ (f i x).atCond r

theorem graphs [Countable I] (h : Local.Traces P) (f : I → X → Value P) (p : P)
    (fn : FunctionAt f p) :
    ∃ q ≤ p, ∃ s : Local.Codes (P × X) I,
      ∀ i x, ∀ r ≤ q, (column (s i).val x).atCond r ↔ (f i x).atCond r := by
  let D (i : I) := {d : P | (d ≤ p ∧ ∃ x, (f i x).atCond d) ∨ ¬ Compatible d p}
  have dense (i) (d) : ∃ s ≤ d, s ∈ D i := by
    by_cases k : Compatible d p
    · obtain ⟨r,rd,rp⟩ := k
      obtain ⟨s,sr,x,a⟩ := (some_at ..).mp (fn.total i) r rp
      exact ⟨s,sr.trans rd,.inl ⟨sr.trans rp,x,a⟩⟩
    exact ⟨d,le_rfl,.inr k⟩
  obtain ⟨q,l,S,c,hit⟩ := h I inferInstance D dense p
  let t (i : I) := {a : P × X | a.1 ∈ S ∧ a.1 ≤ p ∧ (f i a.2).atCond a.1}
  have sz (i) : #(t i) ≤ ℵ₀ := by
    have u : Set.InjOn Prod.fst (t i) := by
      rintro ⟨r,x⟩ ⟨_,k,a⟩ ⟨s,y⟩ ⟨_,_,b⟩ (e : r = s)
      subst s
      exact Prod.ext rfl (fn.single r k i x y a b)
    let e : t i → S := fun a => ⟨a.val.1,a.property.1⟩
    have inj : Function.Injective e :=
      fun a b eq => Subtype.ext (u a.property b.property (congrArg Subtype.val eq))
    exact (mk_le_of_injective inj).trans (le_aleph0_iff_set_countable.mpr c)
  refine ⟨q,l,fun i => ⟨t i,sz i⟩,?_⟩
  intro i x r hr
  constructor
  · intro a
    apply (f i x).regular
    intro s hs
    obtain ⟨v,k,d,m,vd⟩ := a s hs
    exact ⟨v,k,Value.down _ vd m.2.2⟩
  intro a s hs
  obtain ⟨d,m,b,v,k,e⟩ := hit i s (hs.trans hr)
  have vp := ((k.trans hs).trans hr).trans l
  obtain ⟨dp,y,g⟩ := b.resolve_right (fun bad => bad ⟨v,e,vp⟩)
  obtain rfl := fn.single v vp i y x (Value.down _ e g) (Value.down _ (k.trans hs) a)
  exact ⟨v,k,d,⟨m,dp,g⟩,e⟩

theorem omegaList (h : Local.Traces P) (hi : ℵ₀ ≤ κ) (pow : κ ^ ℵ₀ ≤ κ) (sz : #P ≤ κ) :
    OmegaList P κ := by
  have : Countable (Index ℵ₀) := mk_le_aleph0_iff.mp (mk_ord_toType _).le
  have small : #(P × Index κ) ≤ κ := Continuum.Iteration.ListName.prod hi sz (mk_ord_toType _).le
  exact ⟨_,Local.small hi pow small,fun s i => column (s i).val,graphs h⟩


theorem unit_power (l : OmegaList Unit κ) : κ ^ ℵ₀ ≤ κ := by
  obtain ⟨Z,small,G,cov⟩ := l
  have r (g : Index ℵ₀ → Index κ) : ∃ z, ∀ i x, (G z i x).atCond () ↔ x = g i := by
    obtain ⟨_,_,z,e⟩ := cov (fun i x => Value.const Unit (x = g i)) ()
      ⟨fun i => (some_at ..).mpr fun p _ => ⟨p,le_rfl,g i,rfl⟩,
        fun _ _ _ _ _ hx hy => Eq.trans hx (Eq.symm hy)⟩
    exact ⟨z,fun i x => e i x () le_rfl⟩
  choose code eq using r
  have inj : Function.Injective code := by
    intro f g e
    funext i
    exact (eq g i _).mp (e ▸ (eq f i _).mpr rfl)
  have b := (mk_le_of_injective inj).trans small
  rwa [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType] at b

theorem power_value [Nonempty P] (l : OmegaList P κ) :
    Common.sameSize (bSet.functions (ground P (ℵ₀ : Cardinal.{0}).ord) (ground P κ.ord))
      (ground P κ.ord) = ⊤ := by
  obtain ⟨Z,sz,G,cov⟩ := l
  let A := Coordinates.ord P (ℵ₀ : Cardinal.{0}).ord
  let B := Coordinates.ord P κ.ord
  let F (z : Z) := (A.prod B).write (Function.uncurry (G z))
  have all (y : Obj P) (p : P)
      (h : (y ∈ᴮ bSet.functions (ground P (ℵ₀ : Cardinal.{0}).ord) (ground P κ.ord)).atCond p) :
      (y ∈ᴮ family F).atCond p := by
    apply (family_mem ..).mpr
    intro q k
    rw [ground_eq,ground_eq] at h
    obtain ⟨sub,fn⟩ := trace_function A B (Value.down _ k h)
    obtain ⟨r,b,z,e⟩ := cov _ q fn
    refine ⟨r,b,z,(A.prod B).reconstruct _ (Value.down _ b sub) ?_⟩
    exact fun ⟨i,x⟩ => e i x
  refine inf_eq_top_iff.mpr ⟨?_,constant_bound _ isRegular_aleph0.ord_pos.ne'⟩
  apply top_unique
  intro p _
  obtain ⟨f,hf⟩ := family_cover F sz p
  apply le_cone.mp
  apply le_iSup_of_le f
  rw [le_cone,cover_iff]
  exact ⟨fun y q k m => hf.1 y q k (all _ _ m),
    fun y z i q k m u => hf.2 y z i q k (all _ _ m) (all _ _ u)⟩

end
end Neutral.Target
