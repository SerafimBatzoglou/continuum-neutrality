import PaperII.SemiControl

/-! # Codes for countable families and names

All codes are individual cells of the same type used by the prefix
arguments. This makes the new closure requirements available even
to suborders of the full iteration. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

open Cardinal
def SmallFamily {X : Type} (s : Family X) := s.Countable ∧ ∀ m ∈ s, m.Countable

abbrev Panel (X : Type) := {s : Family X // SmallFamily s}

structure Codes (L : Book θ) where
  ticket : Panel (Cell L) ↪ Cell L
  label : (Whole L → Cell L) ↪ Cell L

namespace Codes
variable {X : Type} {κ : Cardinal.{0}}

def listing (f : Option (ℕ → X)) : Set X :=
  match f with
  | none => ∅
  | some g => range g

theorem listed (s : Set X) (c : s.Countable) : ∃ f, listing f = s := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · exact ⟨none,rfl⟩
  obtain ⟨f,e⟩ := c.exists_eq_range h
  exact ⟨some f,e.symm⟩

theorem listing_bound (h : ℵ₀ ≤ κ) (x : #X ≤ 2 ^ κ) :
    #(Option (ℕ → X)) ≤ 2 ^ κ := by
  rw [mk_option,mk_arrow,lift_id,lift_id,mk_nat]
  have b := h.trans (cantor κ).le
  refine add_le_of_le b ?_ (one_le_aleph0.trans b)
  apply (power_le_power_right x).trans
  rw [← power_mul]
  exact power_le_power_left two_ne_zero (mul_le_of_le h le_rfl h)

theorem panel_bound (h : ℵ₀ ≤ κ) (x : #X ≤ 2 ^ κ) : #(Panel X) ≤ 2 ^ κ := by
  let F := fun u : Option (ℕ → Option (ℕ → X)) => listing '' listing u
  have each (s : Panel X) : ∃ u, F u = s.val := by
    choose f hf using fun m : s.val => listed m.val (s.property.2 _ m.property)
    have : Countable s.val := s.property.1.to_subtype
    obtain ⟨u,w⟩ := listed (range f) (countable_range _)
    refine ⟨u,?_⟩
    unfold F
    rw [w]
    ext m
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      rw [hf]
      exact t.property
    intro g
    exact ⟨_,mem_range_self ⟨m,g⟩,hf ⟨m,g⟩⟩
  choose f hf using each
  refine (mk_le_of_injective (f := f) ?_).trans (listing_bound h (listing_bound h x))
  exact fun a b e => Subtype.ext ((hf a).symm.trans ((congrArg F e).trans (hf b)))

def showCell (g : Stage θ ↪ Whole L) :
    Fin 8 × Stage θ × Whole L × Set (Whole L) → Cell L
  | ⟨0,_,p,_⟩ => plan p
  | ⟨1,_,_,d⟩ => many d
  | ⟨2,i,_,_⟩ => time i
  | ⟨3,_,_,d⟩ => span (g ⁻¹' d)
  | ⟨4,i,p,_⟩ => localCell i (.past (p.cut i))
  | ⟨5,i,p,_⟩ => localCell i (.next (p.view i))
  | ⟨6,i,_,d⟩ => localCell i (.before ((fun p => p.cut i) '' d))
  | ⟨7,i,_,d⟩ => localCell i (.after ((fun p => p.view i) '' d))

theorem onto (g : Stage θ ↪ Whole L) (i : Stage θ) : Function.Surjective (showCell g) := by
  let p := g i
  rintro (v|d|j|s|⟨j,u⟩)
  · exact ⟨(0,i,v,∅),rfl⟩
  · exact ⟨(1,i,p,d),rfl⟩
  · exact ⟨(2,j,p,∅),rfl⟩
  · exact ⟨(3,i,p,g '' s),congrArg span (preimage_image_eq s g.injective)⟩
  cases u with
  | past y => exact ⟨(4,j,y.send,∅),by simp [showCell,Plan.restore]⟩
  | next y =>
    obtain ⟨v,rfl⟩ := view_onto y
    exact ⟨(5,j,v,∅),rfl⟩
  | before d =>
    have h : Function.Surjective (fun p : Whole L => p.cut j) :=
      fun y => ⟨y.send,Plan.restore y⟩
    exact ⟨(6,j,p,(fun p => p.cut j) ⁻¹' d),by simp [showCell,image_preimage_eq _ h]⟩
  | after d =>
    have h : Function.Surjective (fun p : Whole L => p.view j) := fun y => view_onto y
    exact ⟨(7,j,p,(fun p => p.view j) ⁻¹' d),by simp [showCell,image_preimage_eq _ h]⟩

end Codes

theorem codes (h : ℵ₀ < θ) (g : Stage θ ↪ Whole L) : Nonempty (Codes L) := by
  have ht : ℵ₀ < #(Stage θ) := (mk_ord_toType θ).symm ▸ h
  have u := mk_le_of_injective g.injective
  have k := ht.le.trans u
  have v := (cantor #(Whole L)).le
  have b := k.trans v
  have i : Nonempty (Stage θ) := mk_ne_zero_iff.mp (aleph0_pos.trans ht).ne'
  have z : #(Cell L) ≤ 2 ^ #(Whole L) := by
    apply (mk_le_of_surjective (Codes.onto g (Classical.choice i))).trans
    simp only [mk_prod,lift_id,mk_set]
    exact mul_le_of_le b ((mk_le_aleph0_iff.mpr inferInstance).trans b)
      (mul_le_of_le b (u.trans v) (mul_le_of_le b v le_rfl))
  have e : 2 ^ #(Whole L) ≤ #(Cell L) := by
    rw [← mk_set]
    exact mk_le_of_injective mi
  have y : #(Whole L → Cell L) ≤ #(Cell L) := by
    rw [mk_arrow,lift_id,lift_id]
    apply (power_le_power_right z).trans
    rwa [← power_mul,mul_eq_self k]
  exact ⟨⟨Classical.choice ((le_def _ _).mp ((Codes.panel_bound k z).trans e)),
    Classical.choice ((le_def _ _).mp y)⟩⟩

namespace Codes
variable (c : Codes L)

def known : Knows (Cell L) := fun s m => ∀ h : SmallFamily s, c.ticket ⟨s,h⟩ ∈ m

theorem suitable : Suitable c.known := by
  intro s _
  by_cases t : SmallFamily s
  · exact (Often.include_one (c.ticket ⟨s,t⟩)).mono fun _ h _ => h
  exact Often.all fun _ _ p => (t p).elim

theorem visit_panel (P : Family (Cell L) → Model L → Prop)
    (g : ∀ s, SmallFamily s → Often (P s)) :
    Often fun m => ∀ s, SmallFamily s → c.known s m → P s m :=
  (visit c.ticket.injective fun x => g x.val x.property).mono
    fun _ h s t y => h ⟨s,t⟩ (y t)

def records : Knows (Cell L) := fun s m => SmallFamily s ∧ c.known s m

theorem visit_records (P : Family (Cell L) → Model L → Prop)
    (g : ∀ s, SmallFamily s → Often (P s)) :
    Often fun m => ∀ s, c.records s m → P s m :=
  (c.visit_panel P g).mono fun _ h s a => h s a.1 a.2

end Codes

end Outer

end
end PaperII.Towers
