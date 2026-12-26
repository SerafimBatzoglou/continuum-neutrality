import Neutral.UGraph
/-! A writer with local successful rows produces the literal U sentence. -/
namespace Neutral.UBool
open Moore Moore.PsiBool Moore.Reading ListStep ListStep.Prefix DBool Ordinal
open Continuum (Value)
open Continuum.Value (imp_at)
noncomputable section
variable {P : Type} [Preorder P] {p q : P} {X : Data P} {T : Iteration.Table P} {δ : I}
  {f : WriterName P} {Z : I → Choice P Moore.Word}

theorem along_at (h : Iteration.Ladder T) (c : CutsAt p X T)
    (l : q ≤ p) (m : AtLimit δ) {y : Row δ} (e : (inputsOf h X).fixes q y)
    {w : Writer} (d : ∀ n, (f (y.1.seq n)).pick q (w (y.1.seq n)))
    {t : ℕ} {U : O → O → Value P}
    (a : ∀ n ≥ t, (U (lv (y.1.seq n)) (w (y.1.seq n)).1).atCond q) :
    (along (G X f Z) (lv δ) t U).atCond q := by
  refine all_num.mpr fun n => (imp_at ..).mpr fun r k b => all_lv.mpr fun i =>
    (imp_at ..).mpr fun s u v => all_num.mpr fun j => (imp_at ..).mpr ?_
  intro z g f'
  obtain rfl := (at_entry h c l m e n i s (u.trans k)).mp v
  have eq := (size_at (X := X) (Z := Z) (d n) j z (g.trans (u.trans k))).mp f'
  subst j
  exact Value.down _ (g.trans (u.trans k)) (a _ ((Local.leN q t n r k).mp b))

theorem good_at (h : Iteration.Ladder T) (c : CutsAt p X T)
    (l : q ≤ p) (m : AtLimit δ) {z : Moore.Word} (v : (Z δ).pick q z)
    (w : Done (inputsOf h X) f δ q z) :
    (good (G X f Z) (lv δ)).atCond q := by
  obtain ⟨y,u,e,d,⟨⟨t,a⟩,b⟩,j,r⟩ := w
  refine ⟨⟨exO_at (natCast_lt_omega0 t) (along_at h c l m e d ?_),all_num.mpr ?_⟩,
    exO_at (natCast_lt_omega0 j) (all_num.mpr fun k => all_num.mpr fun n => ?_)⟩
  · intro n tn
    refine all_num.mpr fun k => (imp_at ..).mpr ?_
    intro r g o
    have low := (Local.ltN r _ _).get o
    apply Value.down _ g
    apply ((letter_at (d n) k).iff (column_at v k)).of
    rw [pad,dite_eq_left low]
    exact (a n tn ⟨k,low⟩) ▸ Iff.rfl
  · intro k
    obtain ⟨t,g⟩ := b k
    exact exO_at (natCast_lt_omega0 t) (along_at h c l m e d fun n z =>
      (Local.ltN q _ _).of (g n z))
  · apply ((arithmetic q).paired j k n).imp ((input_at h e k).iff (column_at v n)) |>.of
    rintro rfl
    rw [r]
    rfl

variable [Nonempty P]

theorem supply (a : ∀ N : Input P, Serves N) : Supply P := by
  intro X p e
  obtain ⟨T,h,c⟩ := schedule e
  obtain ⟨f,Z,u⟩ := choices (a (inputsOf h X))
  have v : (allO ω₁ fun i => implies (lim i) (good (G X f Z) i)).atCond p := by
    refine all_lv.mpr fun d => (imp_at ..).mpr fun q l k => Value.regular _ ?_
    intro r t
    obtain ⟨s,b,z,w⟩ := (Z d).full r
    have m := Check.limit_iff.mp ((Local.limit q d).get k)
    exact ⟨s,b,good_at h c (b.trans (t.trans l)) m w (u _ m _ _ w)⟩
  exact ⟨p,le_rfl,graphs f Z,checked (arithmetic p),total_at p,v⟩

theorem literal {θ : Cardinal.{0}} (o : CHDom.Frame P θ) (a : ∀ N : Input P, Serves N) :
    Boolean.Forces P Pred.uClaim := closed o (supply a)

end
end Neutral.UBool
