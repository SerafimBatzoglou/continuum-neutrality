import Neutral.DSample
/-! Eliminate the uncountable guarded quantifiers by a single decision
of the selected ordinal. The other coordinates remain undecided. -/
namespace Neutral.Random.On
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory
open Continuum (Value)
open Continuum.Value (some_at imp_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {v w : B μ} {F G : Ω → Prop} {p : Condition μ}

theorem rewriteOn (u : Stable p v w) (h : On p w G) (a : Holds p (fun x => G x ↔ F x)) :
    On p v F := by
  constructor
  · intro q l b
    filter_upwards [a.down l,h.yes q l ((u q l).mp b)] with x e f using e.mp f
  · intro q l b
    filter_upwards [a.down l,h.no q l ((u.neg q l).mp b)] with x e f using fun z => f (e.mpr z)

theorem dense [IsFiniteMeasure μ] (h : ∀ q ≤ p, ∃ r ≤ q, On r v F) : On p v F := by
  constructor
  · intro q l a
    apply value_iff.mp
    intro r k
    obtain ⟨s,m,u⟩ := h r (k.trans l)
    exact ⟨s,m,u.get (Value.down _ (m.trans k) a)⟩
  · intro q l a
    apply value_iff.mp
    intro r k
    obtain ⟨s,m,u⟩ := h r (k.trans l)
    exact ⟨s,m,u.neg.get (Value.down _ (m.trans k) a)⟩

theorem selected {f g : O → B μ} (i : I) (h : ∀ j, Local p (f (lv j)) (i = j))
    (u : On p (g (lv i)) F) :
    On p (exO ω₁ fun j => f j ⊓ g j) F := by
  apply rewriteOn _ u (Filter.Eventually.of_forall fun _ => Iff.rfl)
  intro q l
  constructor
  · intro a
    apply Value.regular
    intro r m
    obtain ⟨s,k,j,b,c⟩ := (some_at ..).mp a r m
    obtain rfl := (h j s (k.trans (m.trans l))).mp b
    exact ⟨s,k,c⟩
  exact fun b => exO_at (lv_lt i) ⟨(h i _ l).mpr rfl,b⟩

theorem guarded {f g : O → B μ} (i : I) (h : ∀ j, Local p (f (lv j)) (i = j))
    (u : On p (g (lv i)) F) :
    On p (allO ω₁ fun j => implies (f j) (g j)) F := by
  apply rewriteOn _ u (Filter.Eventually.of_forall fun _ => Iff.rfl)
  intro q l
  constructor
  · exact fun b => (imp_at ..).mp (all_lv.mp b i) _ le_rfl ((h i _ l).mpr rfl)
  refine fun b => all_lv.mpr fun j => (imp_at ..).mpr ?_
  intro r m a
  obtain rfl := (h j r (m.trans l)).mp a
  exact Value.down _ m b

theorem left [IsFiniteMeasure μ] {A : Prop} (h : Local p v A) (u : A → On p w F) :
    On p (v ⊓ w) (fun x => A ∧ F x) := by
  by_cases a : A
  · exact (of_local h).and (u a)
  exact ⟨fun _ l b => (a ((h _ l).mp b.1)).elim,
    fun _ _ _ => Filter.Eventually.of_forall fun _ t => a t.1⟩
end
end Neutral.Random.On

namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory Random
open Continuum (Value)
open Continuum.Value (some_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : Condition μ} {X : Data (Condition μ)} {T : Iteration.Table (Condition μ)}

def loc (C : LadderTable) (d : I) (n : ℕ) : I := lev (C (lv d) n)

theorem choose_row (h : Iteration.Ladder T) (s : Sample p X T) (a : CutsAt p X T)
    (d : I) (l : AtLimit d) (n : ℕ) (q : Condition μ) (b : q ≤ p) :
    ∃ r ≤ q, ∃ i : I, Holds r (fun x => loc (s.N.Z.C x) d n = i) ∧
      ∀ j : I, Local r (entry X (lv d) n (lv j)) (i = j) := by
  have lim : Order.IsSuccLimit (point (index (lv_lt d))) := by rw [point_index]; exact l
  obtain ⟨r,k,y,m⟩ := (some_at ..).mp ((h _ lim q).1 n) q le_rfl
  have val := decided h s.link (d := lv d) ⟨lv_lt _,l⟩ m
  let i := lev (point y)
  refine ⟨r,k,i,Filter.Eventually.mono val fun _ z => congrArg lev z,fun j => ?_⟩
  have row (u : I) : Local r (X 5 [lv d,n,lv u]) (i < u) := by
    intro t e
    rw [a _ _ _ (lv_lt _) (natCast_lt_omega0 n) (lv_lt _) t (e.trans (k.trans b)),
      compare_at h (lv_lt _) l m _ t e,← lv_ord,show lv i = _ from lv_lev (point_lt y)]
  apply (Local.all (a := ω₁) (fun u => (row u).iff (Local.lt r j u))).cast
  constructor
  · exact fun g => le_antisymm
      (le_of_not_gt fun v => lt_irrefl i ((g i).mpr v))
      (le_of_not_gt fun v => lt_irrefl j ((g j).mp v))
  · rintro rfl
    exact fun _ => Iff.rfl

variable [IsFiniteMeasure μ]

theorem exact_row (h : Iteration.Ladder T) (s : Sample p X T) (a : CutsAt p X T)
    (d : I) (l : AtLimit d) (n : ℕ) (j : I) :
    On p (entry X (lv d) n (lv j)) (fun x => s.N.Z.C x (lv d) n = lv j) := by
  apply On.dense
  intro q b
  obtain ⟨r,k,i,v,e⟩ := choose_row h s a d l n q b
  refine ⟨r,k,On.rewriteOn (Stable.refl _ _) (On.of_local (e j)) ?_⟩
  filter_upwards [v,ladderRow h s.link d l r] with x f w
  rw [← f,loc,← lv_inj.eq_iff,lv_lev ((w.2.1 _).trans (lv_lt _))]

end
end Neutral.DBool
