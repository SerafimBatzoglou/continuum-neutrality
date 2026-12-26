import PaperII.HighPathStream

/-! # Local scan certificates for a named word -/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Display
open NamedGame
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {K : Game.Cuts a b c} {C : Iteration.Table P}

namespace Screen
variable (R : Screen P X K C) {i j : Level} {x y : X}

abbrev Scan := ℕ → ℕ → ℕ

def row (i : Level) : Choice P X :=
  ⟨R.stream.pick i,R.stream.lower,R.stream.same,R.stream.total i⟩

def Cert (x y : X) (q : P) (f : Scan) :=
  ∃ m w, SoundMark C q m ∧ Mark.Ready m a b (R.node x) (R.node y) ∧
    Check.Passes (Check.table (Mark.guess m)) a b (R.node x) (R.chart x) (R.chart y) w f ∧
    ∀ k < Moore.Reading.height (Mark.guess m (otp (R.node y) ω₁)) (otp (R.node x) ω₁),
      Local q (R.word y k) (w k = true)

def obligation (δ j : Level) (p : P) (f : Scan) : Prop :=
  ∀ q ≤ p, ∀ x y, R.stream.pick j q x → R.stream.pick δ q y → j < δ →
    Sample.Ticket C K (R.node x) (R.node y) q (R.word y) → R.Cert x y q f

theorem scan_possible (δ j : Level) (p : P) : ∃ q ≤ p, ∃ f, R.obligation δ j q f := by
  by_cases h : ∃ q ≤ p, ∃ x y, R.stream.pick j q x ∧ R.stream.pick δ q y ∧ j < δ ∧
      Sample.Ticket C K (R.node x) (R.node y) q (R.word y)
  · obtain ⟨q,l,x,y,m,n,e,d,w,s,⟨ready,pass⟩,bits⟩ := h
    obtain ⟨f,g⟩ := (Check.passes_iff (hc := K.mu) (R.mono m n e)
      (R.good x) (R.good y)).mpr pass
    refine ⟨q,l,f,?_⟩
    intro r k u v a b _ _
    obtain rfl := R.stream.same a (R.stream.lower k m)
    obtain rfl := R.stream.same b (R.stream.lower k n)
    refine ⟨d,w,?_,ready,g,fun _ h => (bits _ h).down k⟩
    intro δ lt lim n x j
    obtain ⟨y,eq,a⟩ := s δ lt lim n x j
    exact ⟨y,eq,Value.down _ k a⟩
  exact ⟨p,le_rfl,fun _ _ => 0,fun q k x y a b e t => (h ⟨q,k,x,y,a,b,e,t⟩).elim⟩

theorem scans (δ j : Level) : ∃ D : Choice P Scan, ∀ p f, D.pick p f → R.obligation δ j p f :=
  Choice.choose _ (R.scan_possible δ j) (fun _ _ _ l e q k => e q (k.trans l))

def scanner (δ j : Level) := (R.scans δ j).choose

end Screen

end Display

end
end PaperII.HighPath
