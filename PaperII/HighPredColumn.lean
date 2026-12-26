import PaperII.HighPredIndices

/-! # Every bit in one column is eventually correct on the ladder

The witness column is chosen before the output bit. Lengths and rows
can be decided locally for that bit. -/
namespace PaperII.HighRandom
open Continuum Set Filter Neutral MeasureTheory Moore Moore.Reading Moore.PsiBool DBool Ordinal
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] {D : Data (Cond P X)} {p q : Cond P X} {δ : I}
    (t : Local.Traces P)
namespace ReadPred
open Continuum.Value (some_at all_at imp_at)

def out (D : Data (Cond P X)) (δ : I) (k : ℕ) := cell D 6 (lv δ) k
def guess (D : Data (Cond P X)) (i : I) (j k : ℕ) := cell D 21 (lv i) (Nat.pair j k)

def predicts (D : Data (Cond P X)) (δ : I) :=
  ⨆ j : ℕ, ⨅ k : ℕ, ⨆ m : ℕ, ⨅ n : Ici m, ⨅ i : Iio δ,
    implies (entry D (lv δ) n.val (lv i.val)) (agree (out D δ k) (guess D i.val j k))

theorem following {m n : ℕ} {i : I} {d : O} {U : O → O → Value (Cond P X)}
    (v : (along D d m U).atCond p) (l : q ≤ p) (o : m ≤ n)
    (e : (entry D d n (lv i)).atCond q) (b : ℕ) (w : (cell D 20 (lv i) b).atCond q) :
    (U (lv i) b).atCond q := by
  have a := (imp_at ..).mp (all_num.mp v n) q l ((Local.leN q m n).of o)
  have c := (imp_at ..).mp (all_lv.mp a i) q le_rfl e
  exact (imp_at ..).mp (all_num.mp c b) q le_rfl w

theorem forced (e : Legal p D) (l : AtLimit δ) : (predicts D δ).atCond p := by
  obtain ⟨⟨b,c⟩,d⟩ := e.raw δ l
  apply (some_at ..).mpr
  intro a u
  obtain ⟨x,v,j,read⟩ := Decoder.pickNat (Value.down _ u d)
  refine ⟨x,v,j,(all_at ..).mpr fun k => (some_at ..).mpr ?_⟩
  intro y w
  let z := Nat.pair j k
  have col := (imp_at ..).mp (all_num.mp (all_num.mp read k) z) x le_rfl
    ((e.arith.paired j k z x (v.trans u)).mpr rfl)
  have yp := w.trans (v.trans u)
  obtain ⟨r,f,s,h⟩ := Decoder.pickNat (Value.down _ yp b)
  obtain ⟨r',g,t,o⟩ := Decoder.pickNat (Value.down _ (f.trans yp) (all_num.mp c z))
  refine ⟨r',g.trans f,max s t,(all_at ..).mpr fun n => (all_at ..).mpr fun i =>
    (imp_at ..).mpr ?_⟩
  intro q hq ent
  apply Value.regular
  intro a aq
  have ap := aq.trans (hq.trans (g.trans (f.trans yp)))
  obtain ⟨b,k',m,len⟩ := Decoder.pickNat
    (Value.down _ ap (all_lv.mp e.total i.val))
  have L := (imp_at ..).mp (all_num.mp len m).2 b le_rfl ((Local.eqN b m m).of rfl)
  have atb := Value.down _ (k'.trans aq) ent
  have br := k'.trans (aq.trans hq)
  have grow := following o br (le_trans (le_max_right ..) n.property) atb m L
  have ok := following h (br.trans g) (le_trans (le_max_left ..) n.property) atb m L
  have same := (imp_at ..).mp (all_num.mp ok z) b le_rfl grow
  have col' := Value.down _ (br.trans (g.trans (f.trans w))) col
  refine ⟨b,k',HighPath.Literal.Wires.eqn ?_⟩
  intro q' m'
  exact (Iff.intro ((imp_at ..).mp col'.1 q' m') ((imp_at ..).mp col'.2 q' m')).trans
    (Iff.intro ((imp_at ..).mp same.2 q' m') ((imp_at ..).mp same.1 q' m'))

end ReadPred
end
end PaperII.HighRandom
