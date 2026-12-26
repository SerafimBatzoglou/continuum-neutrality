import PaperII.CHFirstProtect

/-! # Ground parameters for the terminal game -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)

open Moore.Iteration.Skolem (Often)
open HighPath (Tag visit select)
open Game.Forced

abbrev World := HighPath.Tag P (Fiber e)
abbrev Marks := c.ToType ↪ World e

theorem Step.packed : Function.Injective (Step.pack e) := by
  rintro ⟨p,s,x⟩ ⟨q,t,y⟩ h
  have hp := congrArg Fiber.base h
  change p = q at hp
  cases hp
  have g := (Step.pick_iff e ⟨p,s,x⟩ p _).mpr rfl
  rw [h] at g
  cases Option.some.inj ((Step.pick_iff e ⟨p,t,y⟩ p _).mp g)
  rfl

theorem marks_nonempty [Nonempty P] : Nonempty (Marks e) := by
  obtain ⟨s,_,_⟩ := Stem.start T.cuts countable_empty
  let p := Classical.arbitrary P
  let i := ListStep.Tower.next s.top
  let row (x : c.ToType) (j : I) := if j = i then (⟨fun _ => x,fun _ => false⟩ : Row c)
    else s.rows j
  have orig (x) (j : I) (l : j ≤ s.top) : row x j = s.rows j :=
    ite_eq_right (ne_of_lt (l.trans_lt (ListStep.Tower.next_high _)))
  let stem (x) : Stem a b c := ⟨s.top,row x,fun j l => by rw [orig x j l]; exact s.good j l,
    fun j l k m => by rw [orig x j l,orig x k (m.le.trans l)]; exact s.strict j l k m,
    fun j l w z h => by
      rw [orig x j l] at h
      obtain ⟨k,m,v⟩ := s.cont j l w z h
      exact ⟨k,m,by rw [orig x k (m.le.trans l)]; exact v⟩⟩
  let tag (x) : Fiber e := (p,Step.letter e (stem x))
  refine ⟨⟨fun x => Tag.next (tag x),?_⟩⟩
  intro x y h
  have l := congrArg Fiber.letter (Tag.next.inj h)
  have eq := congrArg e.name l
  change e.name (Step.letter e (stem x)) = e.name (Step.letter e (stem y)) at eq
  rw [Step.letter,Step.letter,(e.full _).choose_spec,(e.full _).choose_spec] at eq
  have m := congrArg (fun d : Mix.Name P (Label a b c) =>
    (d.val (some (stem x))).atCond p) eq
  have r : some (stem y) = some (stem x) := Eq.mp m (show some (stem x) = some (stem x) from rfl)
  have f := congrArg (fun t : Stem a b c => (t.rows i).list 0) (Option.some.inj r).symm
  simpa [stem,row] using f

variable {e} (m : Marks e)
namespace Marks
def points (S : Set (World e)) : Set c.ToType := m ⁻¹' S

theorem include_points {X : Set c.ToType} (h : X.Countable) : Often fun S => X ⊆ points m S :=
  (Often.include_set (h.image m)).mono fun _ l => image_subset_iff.mp l

theorem visit_points {R : c.ToType → Set (World e) → Prop} (h : ∀ x, Often (R x)) :
    Often fun S => ∀ x ∈ points m S, R x S := visit m.injective h

theorem visit_mu (K : Game.Cuts a b c) {R : I → Set (World e) → Prop} (h : ∀ x, Often (R x)) :
    Often fun S => ∀ x ∈ (K.dom (points m S)).mu, R x S :=
  visit (m.injective.comp (up_mono K.mu.le).injective) h

theorem visit_state (K : Game.Cuts a b c)
    {R : State a b c → Set (World e) → Prop} (h : ∀ s, Often (R s)) :
    Often fun S => ∀ s, (K.dom (points m S)).Built s → R s S := by
  apply Often.finite (fun S => {s | (K.dom (points m S)).Built s})
    (fun _ cnt => K.built_count (cnt.preimage m.injective)) _ h
  intro S s hs
  obtain ⟨t,fin,sub,u⟩ := K.support (Y := points m S) hs
  refine ⟨m '' t,image_subset_iff.mpr sub,fin.image _,u _ ?_⟩
  exact fun _ j => mem_image_of_mem _ j

theorem visit_tuple (K : Game.Cuts a b c)
    {R : Points a b c → Set (World e) → Prop} (h : ∀ l, Often (R l)) :
    Often fun S => ∀ l, (K.dom (points m S)).Has l → R l S := by
  apply Often.finite (fun S => {l | (K.dom (points m S)).Has l})
    (fun _ cnt => K.has_count (cnt.preimage m.injective)) _ h
  intro S l hl
  refine ⟨m '' K.coords l,image_subset_iff.mpr (K.coords_iff.mpr hl),
    (K.coords_fin _).image _,K.coords_iff.mp ?_⟩
  exact fun _ j => mem_image_of_mem _ j

end Marks

end
end PaperII.CHFirst
