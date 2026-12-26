import Moore.ReadingInput

/-!
# Substitution of bounded input and reading relations into Ψ

The tree and path part is left at its semantic interface.
-/
namespace Moore.Reading.Check
open Ordinal Moore.Syntax Set
open scoped Classical
noncomputable section

def wordOf (r : H) : Word := fun n => decide (Repr.naturals.memRel r n)

theorem word_onto : Function.Surjective wordOf := by
  intro w
  obtain ⟨r,hr⟩ := Repr.naturals.represent (fun n => w n = true)
  refine ⟨r,?_⟩
  funext n
  simp [wordOf,hr]

def ReadingAt (t : H) (i : Address) (d : H) (w : Witness) : Prop :=
  ω₁ < i.1.toOrd.val ∧ i.1.toOrd.val < i.2.1.toOrd.val ∧
  i.2.1.toOrd.val < i.2.2.toOrd.val ∧
  (w.graphs i.2.2.toOrd.property).Valid (tableOf t) i.1.toOrd.val i.2.1.toOrd.val (keyOf d)

theorem address_iff {C : LadderTable} {t d : H} (ht : tableOf t = table C) (i : Address) :
    AtAddress C i (keyOf d) ↔ ∃ w, ReadingAt t i d w := by
  constructor
  · rintro ⟨ha,hb,hc,h,hr⟩
    obtain ⟨w,hw⟩ := (prefix_iff_H h i.2.2.toOrd.property ht (d := d) rfl).mp hr
    exact ⟨w,ha,hb,hc,hw⟩
  · rintro ⟨w,ha,hb,hc,hw⟩
    have h := (ha.trans hb).trans hc
    exact ⟨ha,hb,hc,h,(prefix_iff_H h i.2.2.toOrd.property ht (d := d) rfl).mpr ⟨w,hw⟩⟩

theorem psi_iff (E : Indexing) : Psi E ↔
    ∀ t r : H, IsTable (tableOf t) → ∃ i d w, ReadingAt t i d w ∧
      ∃ p, E.writes (keyOf d) p (wordOf r) := by
  constructor
  · intro h t r ht
    obtain ⟨C,hc,eq⟩ := ht.realize
    obtain ⟨i,A,ha,hw⟩ := h C hc (wordOf r)
    obtain ⟨d,rfl⟩ := key_onto A
    obtain ⟨w,h'⟩ := (address_iff eq.symm i).mp ha
    exact ⟨i,d,w,h',hw⟩
  · intro h C hc r
    obtain ⟨t,ht⟩ := table_onto (table C)
    obtain ⟨d,rfl⟩ := word_onto r
    obtain ⟨i,z,w,hr,hw⟩ := h t d (ht.symm ▸ good_iff.mpr hc)
    exact ⟨i,keyOf z,(address_iff ht i).mpr ⟨w,hr⟩,hw⟩

end
end Moore.Reading.Check
