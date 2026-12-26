import Neutral.DCode
import Neutral.DGuard
/-! Interpret the countable NOR equations, using exact_row only at a
valid limit label. No hypothesis is made on nonlimit entries. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory Random
open Continuum (Value)
open Continuum.Value (some_at)
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {p q : Condition μ} {G X : Data (Condition μ)} {T : Iteration.Table (Condition μ)}
  {δ : I} {r : Moore.Word} {v ρ : ℕ → I}

theorem double {f g : O → B μ} {u : O → O → B μ} {A : Ω → Prop}
    (i j : I) (a : ∀ k, Local q (f (lv k)) (i = k)) (b : ∀ k, Local q (g (lv k)) (j = k))
    (z : On q (u (lv i) (lv j)) A) :
    On q (exO ω₁ fun k => exO ω₁ fun l => f k ⊓ (g l ⊓ u k l)) A := by
  apply On.rewriteOn _ z (Filter.Eventually.of_forall fun _ => Iff.rfl)
  intro s h
  constructor
  · intro y
    apply Value.regular
    intro t m
    obtain ⟨p₁,l,k,d⟩ := (some_at ..).mp y t m
    obtain ⟨p₂,n,w,e,c,r⟩ := (some_at ..).mp d p₁ le_rfl
    have low := n.trans (l.trans (m.trans h))
    obtain rfl := (a k _ low).mp e
    obtain rfl := (b w _ low).mp c
    exact ⟨p₂,n.trans l,r⟩
  exact fun y => exO_at (lv_lt i) (exO_at (lv_lt j)
    ⟨(a i _ h).mpr rfl,(b j _ h).mpr rfl,y⟩)

def leaf (X G : Data (Condition μ)) (δ i : O) :=
  dig G (↑(1 : ℕ)) i (↑(0 : ℕ)) ⊔
  ((exO ω fun j => exO ω fun k => xd G i j k ⊓
    exO ω₁ fun a => label G 25 j a ⊓ (less a δ ⊓ cell X 6 a k)) ⊔
  (exO ω fun j => exO ω fun k => exO ω fun l => cd G i j k l ⊓
    exO ω₁ fun a => exO ω₁ fun b =>
      label G 25 j a ⊓ (label G 25 l b ⊓ entry X a k b)))

def equations (X G : Data (Condition μ)) (δ : O) :=
  allO ω fun i => agree (cell G 27 ω i)
    ((leaf X G δ i)ᶜ ⊓ (exO ω fun j => dig G (↑(2 : ℕ)) i j ⊓ cell G 27 ω j)ᶜ)

def roots (X G : Data (Condition μ)) (δ : O) :=
  allO ω fun k => allO ω fun n =>
    implies (X 17 [k,k,n]) (agree (cell X 6 δ k) (cell G 27 ω n))

variable [IsFiniteMeasure μ]

theorem leaf_on (h : Iteration.Ladder T) (s : Sample p X T) (c : CutsAt p X T)
    (l : q ≤ p) (w : Wired q G r v ρ) (a : Code.Valid r δ v ρ) (i : ℕ) :
    On q (leaf X G (lv δ) i)
      (fun x => Code.Leaf (s.N.Z.C x) (past (s.N.Z.X x) δ) r v i) := by
  refine (On.of_local (w.digit 1 i 0)).or (On.or (On.exN fun j => On.exN fun k =>
    (On.of_local (w.x i j k)).and ?_) (On.exN fun j => On.exN fun k => On.exN fun t =>
    On.left (w.c i j k t) ?_))
  · apply On.selected (v j) (w.val j)
    apply ((On.of_local (Local.lt q (v j) δ)).and (On.of_rep (s.stream (v j) k) q)).cast
    exact fun _ => ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.choose,e.choose_spec⟩⟩
  · intro b
    apply double (v j) (v t) (w.val j) (w.val t)
    exact (exact_row h s c (v j) (a.2.2.2 i j k t b) k (v t)).down l

theorem compute (h : Iteration.Ladder T) (s : Sample p X T) (c : CutsAt p X T)
    (l : q ≤ p) (a : Random.Names.Assignment Ω δ r) (w : Wired q G r a.v a.rank)
    (bits : ∀ i : ℕ, On q (cell G 27 ω i) (fun x => a.T x i = true))
    (arith : Calc p X) (z : (s.N.gives μ δ r a).atCond q) :
    (equations X G (lv δ) ⊓ roots X G (lv δ)).atCond q := by
  have e := value_iff.mp z
  constructor
  · apply On.of _ (Filter.Eventually.mono e fun _ b => b.1)
    exact On.allN fun i => (bits i).iff ((leaf_on h s c l w a.valid i).neg.and
      (On.exN fun j => (On.of_local (w.digit 2 i j)).and (bits j)).neg)
  · refine all_num.mpr fun k => all_num.mpr fun n => ?_
    apply ((On.of_local ((arith.add k k n).down l)).imp
      ((On.of_rep (s.stream δ k) q).iff (bits n))).of
    filter_upwards [e] with x b
    rintro rfl
    rw [b.2 k,two_mul]
end
end Neutral.DBool
