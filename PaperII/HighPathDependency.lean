import PaperII.HighPathDirect
import PaperII.HighPathLiteral
import PaperII.HighPathEscape

/-!
# The dependency sentence at the joint target

At the joint target the menu can directly code the input real,
with no need to consider additional coordinates. Only Φ remains
to be arranged by the other stages of the same iteration.
-/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Literal
open Neutral DBool
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {G D : Data P} {δ : I}

open Display NamedGame
variable {K : Game.Cuts a b c} {T : Iteration.Table P} {θ τ : Cardinal.{0}}

def tables (s : ℕ → Value P) : Data P :=
  fun k args => match k,args with
  | 25,[_,_,j] | 26,[_,_,j] => Value.const _ (Check.index 0 = lev j)
  | 27,[_,i,_] => s (number i/2)
  | _,_ => ⊥

def jointData (s : ℕ → Value P) (R : Screen P X K T) :=
  fields (R.full (code s)) (tables s)

theorem wires (e : Legal p D) (s : ℕ → Value P) (R : Screen P X K T) :
    Wires p (fill D (jointData s R)) s := by
  refine ⟨e.pairs,?_,?_,?_,?_⟩
  · intro n
    change code s (number n) = _
    rw [number_nat]
  · intro i j
    change Local p (Value.const _ (Check.index 0 = lev (lv j))) _
    rw [lev_lv]
    exact Local.const _ _
  · intro i j
    change Local p (Value.const _ (Check.index 0 = lev (lv j))) _
    rw [lev_lv]
    exact Local.const _ _
  intro n
  change s (number n / 2) = _
  rw [number_nat]

def target (D : Data P) (δ : I) := fun k : ℕ => cell D 6 (lv δ) k

set_option maxRecDepth 4800 in
set_option maxHeartbeats 450000 in
theorem deliver (e : Legal p D) (h : Iteration.Ladder T) (s : CutsAt p D T)
    (R : Screen P X K T) (w : ∀ x, R.word x = code (target D δ))
    (ha : ω₁ < a) (ab : a < b) (bc : b < c) (k : AtLimit δ) :
    (eval (fill D (jointData (target D δ) R)) (nums DBool.fixed a b c (lv δ))
      Dependency.post).atCond p := by
  have m := wires e (target D δ) R
  exact ⟨R.reading (code (target D δ)) h s w ha ab bc (tables (target D δ)) DBool.fixed (lv δ),lv_lt δ,limit_at (lv_lt δ) k p,
    graph_at m.lab,graph_at m.ord,m.valid_at δ,m.equations_at D (lv δ),roots_at (D := D) (d := lv δ) e.arith m⟩

theorem supply (u : HighPath.Answers P θ) : DBool.Supply P θ := by
  intro D t p m
  obtain ⟨rfl,e⟩ := legal m
  obtain ⟨T,h,s⟩ := e.schedule
  obtain ⟨δ,k⟩ := omega_limit
  let V : I → ℕ → Value P := fun _ => code (target D δ)
  obtain ⟨a,b,c,ha,ab,bc,g,K,⟨U⟩⟩ := u (Sample.single h V)
  have serves : U.Serves T := fun l y =>
    ⟨_,le_rfl,0,Sample.aligns h V (U.valid l y) _⟩
  let R := display U h serves (fun _ => ⊥) (fun _ _ => δ)
  have bd : Bounds θ a b c (lv δ) :=
    ⟨(ha.trans (ab.trans bc)).le,(ab.trans bc).le,bc.le,lt_ord.mpr g,lv_lt _⟩
  exact ⟨p,le_rfl,a,b,c,lv δ,bd,_,deliver e h s R (fun _ => rfl) ha ab bc k⟩

theorem dependency [Nonempty P] (u : HighPath.Answers P θ) (o : Iteration.Outcome P θ τ) :
    Neutral.Boolean.Forces P Dependency.dClaim := DBool.closed o (supply u)

end Literal

open Neutral Neutral.Long
variable {θ : Long.K}
theorem joint (g : Scheme θ) (h : θ.IsInaccessible) (a : g.Adds)
    (f : @Neutral.Boolean.Forces _ (withCompact g).run.last ⟨Plan.blank _ _⟩ Logic.phi) :
    Joint θ PaperII.P PaperII.Q := by
  let _ := (withCompact g).run.last
  let _ : Nonempty (Weak.Poset θ) := ⟨Plan.blank _ _⟩
  have o := (withCompact g).outcome h (Scheme.compact_adds a)
  have v := answers g h
  have r := second o v
  exact ⟨_,_,_,retains h ⟨o.chain,o.second⟩,
    ⟨Neutral.Boolean.first_large o f (Literal.dependency v o),r.2⟩,r⟩

end
end PaperII.HighPath
