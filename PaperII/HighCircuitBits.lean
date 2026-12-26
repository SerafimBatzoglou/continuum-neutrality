import PaperII.HighCircuitWiring
import PaperII.HighForestBase

/-! # The two nonconstant inputs of each Boolean gate -/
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

variable {g : ℕ → Probability.Label δ} {T : Tape g} {E : ℕ → ℕ → Prop}

theorem pickNat {f : O → Value (Cond P X)} (h : (exO ω f).atCond p) :
    ∃ q ≤ p, ∃ n : ℕ, (f n).atCond q := by
  obtain ⟨q,k,x,t,v⟩ := ex_inst h
  obtain ⟨i,rfl⟩ := lt_omega0.mp t
  exact ⟨q,k,i,v⟩

theorem pickLevel {f : O → Value (Cond P X)} (h : (exO ω₁ f).atCond p) :
    ∃ q ≤ p, ∃ i : I, (f (lv i)).atCond q := by
  obtain ⟨q,k,x,t,v⟩ := ex_inst h
  exact ⟨q,k,lev x,by rwa [lv_lev t]⟩

theorem seqInput {i j k : ℕ} (h : Code.xTest (T.real E) i j k) (D : Data (Cond P X)) :
    source D (g i) = cell D 6 (lv (T.v j)) k := by
  simp only [Code.xTest,Tape.get,Tape.data,Nat.unpair_pair] at h
  rw [h.1]
  cases e : g i <;> simp [e,Probability.Label.xflag] at h
  exact congrArg (fun b : ℕ => cell D 6 _ b) h.2.symm

theorem rowInput {i j k l : ℕ} (h : Code.cTest (T.real E) i j k l) (D : Data (Cond P X)) :
    source D (g i) = entry D (lv (T.v j)) k (lv (T.v l)) := by
  simp only [Code.cTest,Tape.get,Tape.data,Nat.unpair_pair] at h
  rw [h.1,h.2.2]
  cases e : g i <;> simp [e,Probability.Label.cflag] at h
  exact congrArg (fun b : ℕ => entry D _ b _) h.2.1.symm

def pastBit (D G : Data (Cond P X)) (δ : I) (i : ℕ) :=
  exO ω fun j => exO ω fun k => xd G i j k ⊓
    exO ω₁ fun a => label G 25 j a ⊓ (less a (lv δ) ⊓ cell D 6 a k)

def ladderBit (D G : Data (Cond P X)) (i : ℕ) :=
  exO ω fun j => exO ω fun k => exO ω fun l => cd G i j k l ⊓
    exO ω₁ fun a => exO ω₁ fun b =>
      label G 25 j a ⊓ (label G 25 l b ⊓ entry D a k b)

variable (w : Wiring p G (T.real E) r T.v ρ)
include w

theorem past_at {i : ℕ} (l : q ≤ p) (u : (pastBit D G δ i).atCond q) :
    (source D (g i)).atCond q := by
  apply Value.regular
  intro t k
  obtain ⟨a,m,j,y⟩ := pickNat (Value.down _ k u)
  obtain ⟨b,n,z,x,h⟩ := pickNat y
  obtain ⟨c,e,f,v,_,o⟩ := pickLevel h
  obtain rfl := (w.val j f c (e.trans (n.trans (m.trans (k.trans l))))).mp v
  rw [seqInput ((w.x i j z b (n.trans (m.trans (k.trans l)))).mp x)]
  exact ⟨c,e.trans (n.trans m),o⟩

theorem ladder_at {i : ℕ} (l : q ≤ p) (u : (ladderBit D G i).atCond q) :
    (source D (g i)).atCond q := by
  apply Value.regular
  intro t k
  obtain ⟨a,m,j,y⟩ := pickNat (Value.down _ k u)
  obtain ⟨b,n,z,h⟩ := pickNat y
  obtain ⟨c,e,r,x,d⟩ := pickNat h
  obtain ⟨s,f,v,h⟩ := pickLevel d
  obtain ⟨w',b',u',y,g',o⟩ := pickLevel h
  have cp := e.trans (n.trans (m.trans (k.trans l)))
  obtain rfl := (w.val j v w' (b'.trans (f.trans cp))).mp y
  obtain rfl := (w.val r u' w' (b'.trans (f.trans cp))).mp g'
  rw [rowInput ((w.c i j z r c cp).mp x)]
  exact ⟨w',b'.trans (f.trans (e.trans (n.trans m))),o⟩

theorem give {i : ℕ} (l : q ≤ p) (h : (source D (g i)).atCond q) :
    (pastBit D G δ i).atCond q ∨ (ladderBit D G i).atCond q := by
  obtain ⟨j,hj⟩ := T.source i
  obtain ⟨n,hn⟩ := T.target i
  cases e : g i with
  | off | on => rw [e] at h; exact False.elim h
  | history a k =>
    have ok : Code.xTest (T.real E) i j k := by
      simp only [Code.xTest,Tape.get,Tape.data,Nat.unpair_pair,hj,e,Probability.Label.xflag,and_self]
    rw [seqInput ok D] at h
    have b : T.v j < δ := by rw [hj,e]; exact a.property
    exact .inl (exO_at (natCast_lt_omega0 j) (exO_at (natCast_lt_omega0 k)
      ⟨(w.x i j k q l).mpr ok,exO_at (lv_lt (T.v j))
        ⟨(w.val j _ q l).mpr rfl,(lv_ord ..).mpr b,h⟩⟩))
  | ladder d u k z =>
    have ok : Code.cTest (T.real E) i j k n := by
      simp only [Code.cTest,Tape.get,Tape.data,Nat.unpair_pair,hj,hn,e,Probability.Label.cflag,and_self]
    rw [rowInput ok D] at h
    exact .inr (exO_at (natCast_lt_omega0 j) (exO_at (natCast_lt_omega0 k)
      (exO_at (natCast_lt_omega0 n) ⟨(w.c i j k n q l).mpr ok,exO_at (lv_lt (T.v j))
        (exO_at (lv_lt (T.v n)) ⟨(w.val j _ q l).mpr rfl,(w.val n _ q l).mpr rfl,h⟩)⟩)))

theorem inputs (i : ℕ) (D : Data (Cond P X)) :
    Moore.PsiBool.Stable p (pastBit D G δ i ⊔ ladderBit D G i) (source D (g i)) := by
  intro q l
  constructor
  · intro v
    apply Value.regular
    intro t k
    obtain ⟨a,b,u⟩ := v t k
    exact ⟨a,b,u.elim (past_at w (b.trans (k.trans l))) (ladder_at w (b.trans (k.trans l)))⟩
  intro h t k
  exact ⟨t,le_rfl,give w (k.trans l) (Value.down _ k h)⟩

theorem leaf (i : ℕ) (D : Data (Cond P X)) :
    Moore.PsiBool.Stable p (HighPath.Literal.leaf D G (lv δ) i)
      (Continuum.BooleanTest.pull Cond.proj (r i) ⊔ source D (g i)) :=
  (w.input i).or (inputs w i D)

end Decoder
end
end PaperII.HighRandom
