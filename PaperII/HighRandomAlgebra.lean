import PaperII.HighRandomRepresent

/-! # The Boolean algebra at countable generic evaluations -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}
variable {v w : Value (Cond P X)} {I : Type} (t : Local.Traces P)

structure Depicts (v : Value (Cond P X)) (f : Point P → Random.Event X) : Prop where
  tracked : Track f
  at_iff : ∀ a : Cond P X, v.atCond a ↔ ∀ᶠ G in generic a.stem, eval a.event G ≤ f G

theorem Represents.depicts {e : Event P X} (h : Represents v e) :
    Depicts v (eval e) := ⟨track e,h⟩

def code (v : Value (Cond P X)) : Event P X := (realize t v).choose
def val (v : Value (Cond P X)) := eval (code t v)
theorem depicts (v : Value (Cond P X)) : Depicts v (val t v) :=
  (realize t v).choose_spec.depicts

namespace Depicts

theorem top : Depicts (⊤ : Value (Cond P X)) (fun _ => ⊤) :=
  ⟨Track.const _,fun _ => ⟨fun _ => Eventually.of_forall fun _ => le_top,fun _ => trivial⟩⟩

theorem bot : Depicts (⊥ : Value (Cond P X)) (fun _ => ⊥) := by
  refine ⟨Track.const _,fun a => ⟨fun h => False.elim h,fun h => ?_⟩⟩
  obtain ⟨_,m,g⟩ := (a.pos.and h).exists
  exact m (le_bot_iff.mp g)

theorem inf (h : Depicts v f) (k : Depicts w g) :
    Depicts (v ⊓ w) (fun G => f G ⊓ g G) := by
  refine ⟨h.tracked.inf k.tracked,fun a => ?_⟩
  change v.atCond a ∧ w.atCond a ↔ _
  rw [h.at_iff,k.at_iff]
  exact ⟨fun m => (m.1.and m.2).mono fun _ i => le_inf i.1 i.2,
    fun m => ⟨m.mono fun _ i => i.trans inf_le_left,m.mono fun _ i => i.trans inf_le_right⟩⟩

theorem all [Countable I] {V : I → Value (Cond P X)} {F : I → Point P → Random.Event X}
    (h : ∀ i, Depicts (V i) (F i)) :
    Depicts (⨅ i, V i) (fun G => ⨅ i, F i G) := by
  refine ⟨Track.iInf (fun i => (h i).tracked),fun a => ?_⟩
  rw [Value.all_at]
  simp only [fun i => (h i).at_iff, le_iInf_iff, eventually_countable_forall]

theorem similar (h : Depicts v f) (e : ∀ p, ∀ᶠ G in generic p, g G = f G) : Depicts v g := by
  refine ⟨h.tracked.congr e,fun a => ?_⟩
  rw [h.at_iff]
  exact ⟨fun m => (m.and (e _)).mono fun _ i => i.1.trans_eq i.2.symm,
    fun m => (m.and (e _)).mono fun _ i => i.1.trans_eq i.2⟩

include t

theorem compl (h : Depicts v f) : Depicts vᶜ (fun G => (f G)ᶜ) := by
  refine ⟨h.tracked.compl,fun a => ⟨fun m => ?_,fun k b l y => ?_⟩⟩
  · have z := ((track a.event).inf h.tracked).pos
    have k : ∀ᶠ G in generic a.stem, ¬ eval a.event G ⊓ f G ≠ ⊥ := by
      apply z.reject
      intro p l i
      obtain ⟨b,g,e⟩ := ((track a.event).inf h.tracked).condition t i
      exact m b ⟨g.trans l,e.mono fun _ x => x.le.trans inf_le_left⟩
        ((h.at_iff b).mpr (e.mono fun _ x => x.le.trans inf_le_right))
    exact k.mono fun _ i => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (not_not.mp i))
  obtain ⟨_,i,j,o,u⟩ := (b.pos.and (((h.at_iff b).mp y).and
    ((Cond.event_le l).and (k.filter_mono (generic_mono l.1))))).exists
  exact i (le_bot_iff.mp ((le_inf j (o.trans u)).trans_eq inf_compl_eq_bot))

theorem sup (h : Depicts v f) (k : Depicts w g) :
    Depicts (v ⊔ w) (fun G => f G ⊔ g G) := by
  simpa only [compl_inf,compl_compl] using (((h.compl t).inf (k.compl t)).compl t)

theorem some [Countable I] {V : I → Value (Cond P X)} {F : I → Point P → Random.Event X}
    (h : ∀ i, Depicts (V i) (F i)) :
    Depicts (⨆ i, V i) (fun G => ⨆ i, F i G) := by
  simpa only [compl_iInf,compl_compl] using ((all (fun i => (h i).compl t)).compl t)

theorem le (h : Depicts v f) (k : Depicts w g) :
    v ≤ w ↔ ∀ p, ∀ᶠ G in generic p, f G ≤ g G := by
  constructor
  · intro l p
    by_contra e
    obtain ⟨q,_,y⟩ := (h.tracked.le k.tracked).obtain e
    have z : ∀ᶠ G in generic q, f G \ g G ≠ ⊥ :=
      y.mono fun _ b u => b (sdiff_eq_bot_iff.mp u)
    obtain ⟨a,_,d⟩ := (h.tracked.diff k.tracked).condition t z
    have b := (k.at_iff a).mp (l a ((h.at_iff a).mpr (d.mono fun _ i => i.le.trans sdiff_le)))
    obtain ⟨_,m,u,r⟩ := (a.pos.and (b.and d)).exists
    exact m (le_bot_iff.mp ((le_inf u (r.le.trans inf_le_right)).trans_eq inf_compl_eq_bot))
  intro l a e
  exact (k.at_iff a).mpr (((h.at_iff a).mp e).and (l _)|>.mono fun _ z => z.1.trans z.2)

theorem eq (h : Depicts v f) (k : Depicts v g) (p : P) :
    ∀ᶠ G in generic p, f G = g G :=
  (((h.le t k).mp le_rfl p).and ((k.le t h).mp le_rfl p)).mono fun _ l => l.1.antisymm l.2

end Depicts

def truth (f : Point P → Random.Event X) : Value (Cond P X) :=
  Value.close fun a => ∀ᶠ G in generic a.stem, eval a.event G ≤ f G

include t in
theorem Track.depicts (h : Track f) : Depicts (truth f) f := by
  refine ⟨h,fun a => ⟨fun m => ?_,fun k b l => ?_⟩⟩
  · by_contra n
    obtain ⟨p,i,e⟩ := ((track a.event).le h).obtain n
    have y : ∀ᶠ G in generic p, eval a.event G \ f G ≠ ⊥ :=
      e.mono fun _ k u => k (sdiff_eq_bot_iff.mp u)
    obtain ⟨b,l,d⟩ := ((track a.event).diff h).condition t y
    obtain ⟨c,o,r⟩ := m b ⟨l.trans i,d.mono fun _ k => k.le.trans sdiff_le⟩
    obtain ⟨_,x,g,j,w⟩ := (c.pos.and (r.and
      ((Cond.event_le o).and (d.filter_mono (generic_mono o.1))))).exists
    exact x (le_bot_iff.mp ((le_inf g (j.trans (w.le.trans inf_le_right))).trans_eq inf_compl_eq_bot))
  exact ⟨b,le_rfl,((Cond.event_le l).and (k.filter_mono (generic_mono l.1))).mono
    fun _ x => x.1.trans x.2⟩

include t in
theorem Track.val_eq (h : Track f) (p : P) : ∀ᶠ G in generic p, val t (truth f) G = f G :=
  (HighRandom.depicts t _).eq t (h.depicts t) p

end
end PaperII.HighRandom
