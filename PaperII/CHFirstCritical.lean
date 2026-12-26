import PaperII.CHFirstTerm

/-! # Adding one critical ordinal to a countable term model -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}

variable {κ : Cardinal.{0}} (m : Normal κ) (h : κ.ord ≤ c) {E : Set c.ToType}

namespace Normal

theorem all_of {U : Type} {F : Set (Term P c.ToType U)}
    (f : F.Countable) (e : E.Countable)
    (R : Term P c.ToType U → List Bool → List c.ToType → Index κ → Prop)
    (w : ∀ a ∈ F, ∀ t l, {η | R a t l η} ∈ m.U) :
    {η | ∀ a ∈ F, ∀ t l, Uses E l → R a t l η} ∈ m.U := by
  have := f.to_subtype
  have := (tuples_small e).to_subtype
  let A := F × List Bool × tuples E
  let d (x : A) := {η | R x.1.val x.2.1 x.2.2.val η}
  apply m.upward (m.diagonal (X := A) inferInstance d
    (fun x => w x.1.val x.1.property _ _))
  exact fun _ k a u t l j => Set.mem_iInter.mp k (⟨a,u⟩,t,⟨l,j⟩)

theorem same_fun (s : #P < κ) (u : #Y < κ) (f : Index κ → P → Y) :
    ∃ g, {η | f η = g} ∈ m.U := by
  choose g h using fun p => m.small u (fun η => f η p)
  exact ⟨g,m.upward (m.complete s (fun p => {η | f η p = g p}) h)
    (fun _ l => funext fun p => mem_iInter.mp l p)⟩

def fix (s : #P < κ) (u : #Y < κ) (f : Term P c.ToType Y) (t : List Bool) :
    Term P c.ToType Y :=
  fun l => (m.same_fun s u (fun η => f (spread (up h η) t l))).choose

theorem keeps (s : #P < κ) (u : #Y < κ)
    {F : Set (Term P c.ToType Y)} (f : F.Countable) (e : E.Countable)
    (h0 : FixedOn F E) (cl : ∀ a ∈ F, ∀ t, m.fix h s u a t ∈ F) :
    {η | FixedOn F (insert (up h η) E)} ∈ m.U := by
  have r := m.all_of f e (fun a t l η =>
    a (spread (up h η) t l) = m.fix h s u a t l)
    (fun a _ t l => (m.same_fun s u (fun η => a (spread (up h η) t l))).choose_spec)
  exact m.upward r fun _ k => h0.add fun a v t l w => ⟨_,cl a v t,k _ v _ _ w⟩

theorem end_point (f : Index κ → c.ToType) :
    ∃ x : c.ToType, {η | f η < up h η → f η = x} ∈ m.U := by
  let v (η : Index κ) : Index κ :=
    if l : (f η).toOrd.val < κ.ord then ToType.mk ⟨_,l⟩ else η
  obtain ⟨i,k⟩ := m.regress v
  refine ⟨up h i,m.upward k ?_⟩
  intro η b l
  have d := (show (f η).toOrd.val < (up h η).toOrd.val from ToType.mk.symm.strictMono l)
    |>.trans_eq (up_val h η)
  have e : up h (v η) = f η := by
    apply ToType.mk.symm.injective
    apply Subtype.ext
    rw [show ToType.mk.symm (up h (v η)) = (up h (v η)).toOrd from rfl,up_val]
    simp [v,d.trans η.toOrd.property,ToType.toOrd]
  have a : v η < η := (up_mono h).lt_iff_lt.mp (e.trans_lt l)
  exact e.symm.trans (congrArg _ (b a))

def back (f : Term P c.ToType c.ToType) (t : List Bool) :
    Term P c.ToType c.ToType :=
  fun l p => (m.end_point h (fun η => f (spread (up h η) t l) p)).choose

variable [Preorder P]

def End (F : Set (Term P c.ToType c.ToType)) (E : Set c.ToType) (y : c.ToType) :=
  ∀ p, ∀ x ∈ Eval F (insert y E) p, x < y → x ∈ Eval F E p

theorem end_many (s : #P < κ) {F : Set (Term P c.ToType c.ToType)}
    (f : F.Countable) (e : E.Countable) (cl : ∀ a ∈ F, ∀ t, m.back h a t ∈ F) :
    {η | End F E (up h η)} ∈ m.U := by
  have r := m.all_of f e (fun a t l η => ∀ p, a (spread (up h η) t l) p < up h η →
    a (spread (up h η) t l) p = m.back h a t l p) (fun a _ t l =>
      m.upward (m.complete s _ (fun p =>
        (m.end_point h (fun η => a (spread (up h η) t l) p)).choose_spec))
        fun _ k p => mem_iInter.mp k p)
  apply m.upward r
  rintro η v p x ⟨a,u,l,w,k⟩ g
  obtain ⟨t,r,b,rfl⟩ := split w
  exact ⟨_,cl a u t,r,b,fun q l =>
    (v _ u _ _ b q ((k q l).trans_lt g)).symm.trans (k q l)⟩

end Normal

end
end PaperII.CHFirst
