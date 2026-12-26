import PaperII.HighCircuitBits
import PaperII.HighForest
import PaperII.HighCompact
import PaperII.HighPathDependency

/-! # Decoding a predicted output by the literal fixed dependency formula

The code has one Boolean word from the prefix. The evaluation values
of the gates can still be genuinely new in the random extension. -/
namespace PaperII.HighRandom
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (some_at imp_at)
open scoped Classical
noncomputable section
namespace Decoder
open Neutral DBool Probability
variable {P X : Type} [Preorder P]
variable {p q : Cond P X} {G D : Data (Cond P X)} {δ : I}
    {v ρ : ℕ → I} {r : ℕ → Value P}

open HighPath HighPath.Display
variable {g : ℕ → Probability.Label δ} {T : Tape g} {E : ℕ → ℕ → Prop}
    {y F : ℕ → Value (Cond P X)}
    (w : Wiring p G (T.real E) r T.v ρ)
    (values : ∀ i : ℕ, cell G 27 ω i = y i)

include w values in
theorem next (i : ℕ) :
    Moore.PsiBool.Stable p (exO ω fun j => dig G (↑(2 : ℕ)) i j ⊓ cell G 27 ω j)
      (⨆ j : {j // E i j}, y j.val) := by
  have k (j : ℕ) : Local p (dig G (↑(2 : ℕ)) i j) (E i j) := by
    simpa only [Tape.get,Tape.data] using w.fixed 2 i j (by decide)
  intro q l
  constructor
  · intro u
    apply (some_at ..).mpr
    intro b c
    obtain ⟨a,e,j,x,h⟩ := pickNat (Value.down _ c u)
    rw [values] at h
    exact ⟨a,e,⟨j,(k j a (e.trans (c.trans l))).mp x⟩,h⟩
  intro u
  apply Value.regular
  intro b c
  obtain ⟨a,e,j,h⟩ := (some_at ..).mp u b c
  refine ⟨a,e,exO_at (natCast_lt_omega0 j.val) ⟨(k _ a (e.trans (c.trans l))).mpr j.property,?_⟩⟩
  rwa [values]

include w values in
theorem equations (eq : ∀ i, y i =
    (Continuum.BooleanTest.pull Cond.proj (r i) ⊔ source D (g i))ᶜ ⊓
      (⨆ j : {j // E i j}, y j.val)ᶜ) :
    (Literal.equations D G (lv δ)).atCond p := by
  refine all_num.mpr fun i => ?_
  rw [values,eq]
  have z := (leaf w i D).neg.and (next w values i).neg
  exact Literal.Wires.eqn fun q l => (z q l).symm

include values in
theorem roots (e : Calc p D) (eq : ∀ k, y (k+k) = F k)
    (hit : ∀ k : ℕ, Moore.PsiBool.Stable p (F k) (cell D 6 (lv δ) k)) :
    (Literal.roots D G (lv δ)).atCond p := by
  refine all_num.mpr fun k => all_num.mpr fun n => (imp_at ..).mpr ?_
  intro q l h
  obtain rfl := (e.add k k n q l).mp h
  rw [values,eq]
  exact Literal.Wires.eqn fun _ u => (hit k _ (u.trans l)).symm

def tables (v ρ : ℕ → I) (y : ℕ → Value (Cond P X)) : Data (Cond P X) :=
  fun k args => match k,args with
  | 25,[_,i,j] => Value.const _ (v (number i) = lev j)
  | 26,[_,i,j] => Value.const _ (ρ (number i) = lev j)
  | 27,[_,i,_] => y (number i)
  | _,_ => ⊥

def word (X : Type) (r : ℕ → Value P) (w : Moore.Word) : ℕ → Value (Cond P X) :=
  fun i => Continuum.BooleanTest.pull Cond.proj (merge r w i)

variable {a b c : O} {K : Game.Cuts a b c} {J : Type} {L : Iteration.Table (Cond P X)}
    (S : Screen (Cond P X) J K L)

def combine (S : Screen (Cond P X) J K L) (r : ℕ → Value P) (w : Moore.Word)
    (v ρ : ℕ → I) (y : ℕ → Value (Cond P X)) : Data (Cond P X) :=
  fields (S.full (word X r w)) (tables v ρ y)

theorem wiring (e : Legal p D) (r : ℕ → Value P) (w : Moore.Word) (v ρ : ℕ → I)
    (y : ℕ → Value (Cond P X)) : Wiring p (fill D (combine S r w v ρ y)) w r v ρ := by
  refine ⟨e.pairs,?_,?_,?_⟩
  · intro k
    change word X r w (number k) = _
    rw [number_nat]
    rfl
  · intro i j
    change Local p (Value.const _ (v (number i) = lev (lv j))) _
    rw [number_nat,lev_lv]
    exact Local.const _ _
  intro i j
  change Local p (Value.const _ (ρ (number i) = lev (lv j))) _
  rw [number_nat,lev_lv]
  exact Local.const _ _

theorem gates (D : Data (Cond P X)) (r : ℕ → Value P) (w : Moore.Word) (v ρ : ℕ → I)
    (y : ℕ → Value (Cond P X)) (i : ℕ) :
    cell (fill D (combine S r w v ρ y)) 27 ω i = y i := by
  change y (number i) = _
  rw [number_nat]

end Decoder

open Decoder Neutral DBool
variable {P X : Type} [Preorder P] {θ : Cardinal.{0}}

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1400000 in
theorem deliver (u : HighPath.Answers P θ) (t : Local.Traces P)
    {D : Data (Cond P X)} {p : Cond P X} (e : Legal p D) {δ : I} (lim : AtLimit δ)
    (F : ℕ → Value (Cond P X)) (early : ∀ k, Prior D (Iio δ) (F k))
    (hit : ∀ k : ℕ, Moore.PsiBool.Stable p (F k) (cell D 6 (lv δ) k)) :
    ∃ a b c, Bounds θ a b c (lv δ) ∧ ∃ Y : Data (Cond P X),
      (Moore.PsiBool.eval (fill D Y) (nums DBool.fixed a b c (lv δ)) Dependency.post).atCond p := by
  obtain ⟨L,h,s⟩ := e.schedule
  obtain ⟨g,r,E,ρ,y,ranks,eq,output⟩ := forest F early
  obtain ⟨T⟩ := Probability.Tape.exists_tape g
  obtain ⟨a,b,c,l,m,n,z,K,J,S,d⟩ := compact u t h (Decoder.merge r (T.real E))
  have bd : Bounds θ a b c (lv δ) :=
    ⟨(l.trans (m.trans n)).le,(m.trans n).le,n.le,z,lv_lt _⟩
  have w := wiring S e r (T.real E) T.v ρ y
  have f := gates S D r (T.real E) T.v ρ y
  have a' := S.reading (word X r (T.real E)) h s d l m n (Decoder.tables T.v ρ y)
    DBool.fixed (lv δ)
  exact ⟨a,b,c,bd,combine S r (T.real E) T.v ρ y,a',lv_lt δ,limit_at (lv_lt δ) lim p,
    graph_at w.val,graph_at w.rank,w.valid_at (T.valid E ρ ranks),
    Decoder.equations (D := D) w f eq,Decoder.roots (D := D) f e.arith output hit⟩

end
end PaperII.HighRandom
