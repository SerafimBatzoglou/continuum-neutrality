import Neutral.DTruth
import Neutral.GroundLine

/-! Solve every bounded D request over the finite-measure order.
The order may come from a product of arbitrary cardinality. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal Cardinal MeasureTheory Random
open Continuum (Value)
open Continuum.StationaryName (RegularIn)
open Continuum.Value (some_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p q : Condition μ} {X : Data (Condition μ)} {T : Iteration.Table (Condition μ)}
  {δ : I} {r : Moore.Word} {a b c : O}

def tables (μ : Measure Ω) (A : Random.Names.Assignment Ω δ r) : Data (Condition μ) :=
  fun k args => match k,args with
  | 25,[_,i,j] => Value.const _ (A.v (number i) = lev j)
  | 26,[_,i,j] => Value.const _ (A.rank (number i) = lev j)
  | 27,[_,i,_] => event μ {x | A.T x (number i) = true}
  | _,_ => ⊥

def joint (X : Data (Condition μ)) (R : Line (Condition μ) I a b c T)
    (A : Random.Names.Assignment Ω δ r) :=
  fill X (fields R.full (tables μ A))

theorem wired (e : Legal p X) (l : q ≤ p) (R : Line (Condition μ) I a b c T)
    (eq : R.word = r) (A : Random.Names.Assignment Ω δ r) :
    Wired q (joint X R A) r A.v A.rank := by
  refine ⟨fun i j k => (e.pairs i j k).down l,?_,?_,?_⟩
  · intro n
    change Local q (Value.const _ (R.word (number n) = true)) _
    rw [number_nat,eq]
    exact Local.const _ _
  · intro i j
    change Local q (Value.const _ (A.v (number i) = lev (lv j))) _
    rw [number_nat,lev_lv]
    exact Local.const _ _
  · intro i j
    change Local q (Value.const _ (A.rank (number i) = lev (lv j))) _
    rw [number_nat,lev_lv]
    exact Local.const _ _

theorem wires (R : Line (Condition μ) I a b c T) (A : Random.Names.Assignment Ω δ r)
    (i : ℕ) : On q (cell (joint X R A) 27 ω i) (fun x => A.T x i = true) := by
  change On q (event μ {x | A.T x (number i) = true}) _
  rw [number_nat]
  exact On.of_rep (event_rep _ (A.bits i)) _

variable [IsFiniteMeasure μ]

set_option maxRecDepth 4800 in
set_option maxHeartbeats 2400000 in
theorem deliver (e : Legal p X) (h : Iteration.Ladder T) (s : Sample p X T)
    (u : CutsAt p X T) (l : q ≤ p) (R : Line (Condition μ) I a b c T)
    (eq : R.word = r) (base : q ≤ R.base)
    (ha : ω₁ < a) (ab : a < b) (bc : b < c) (k : AtLimit δ)
    (A : Random.Names.Assignment Ω δ r) (z : (s.N.gives μ δ r A).atCond q) :
    (eval (joint X R A) (nums fixed a b c (lv δ)) Dependency.post).atCond q := by
  have bq : CutsAt q X T := fun d n i hd hn hi v m => u d n i hd hn hi v (m.trans l)
  have w := wired e l R eq A
  have y := compute h s u l A w (wires R A) e.arith z
  have f := reading R h bq base ha ab bc (tables μ A) fixed (lv δ)
  exact ⟨f,lv_lt δ,limit_at (lv_lt δ) k q,graph_at w.val,graph_at w.rank,
    w.valid_at A.valid,y⟩

theorem of_solves (ans : Compact.Solves) (reg : RegularIn ℵ₁ (Condition μ)) :
    Supply (Condition μ) (ℵ_ 2) := by
  intro X t p m
  obtain ⟨rfl',e⟩ := legal m
  subst t
  obtain ⟨T,h,u⟩ := e.schedule
  obtain ⟨s⟩ := sample e h
  obtain ⟨p₁,l₁,d,b⟩ := (some_at ..).mp (Random.Names.supply ans (guard e h s u)) p le_rfl
  obtain ⟨p₂,l₂,k,b⟩ := (some_at ..).mp b p₁ le_rfl
  obtain ⟨p₃,l₃,r,b⟩ := (some_at ..).mp b p₂ le_rfl
  obtain ⟨p₄,l₄,S,b⟩ := (some_at ..).mp b p₃ le_rfl
  obtain ⟨q,l₅,A,f,z⟩ := (some_at ..).mp b p₄ le_rfl
  let R := Route.line reg h s.link f
  have le := l₅.trans (l₄.trans (l₃.trans (l₂.trans l₁)))
  have bd : Bounds (ℵ_ 2) S.a S.b S.c (lv d) :=
    ⟨(S.ma.trans (S.ab.trans S.bc)).le,(S.ab.trans S.bc).le,S.bc.le,
      by rw [ord_aleph]; exact S.small,lv_lt _⟩
  exact ⟨q,le,S.a,S.b,S.c,lv d,bd,fields R.full (tables μ A),
    deliver e h s u le R rfl le_rfl S.ma S.ab S.bc k A z⟩

theorem supply (pfa : PhiTree.PFA) (reg : RegularIn ℵ₁ (Condition μ)) :
    Supply (Condition μ) (ℵ_ 2) :=
  of_solves (Compact.solve pfa) reg

end
end Neutral.DBool
