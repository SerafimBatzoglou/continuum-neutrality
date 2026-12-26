import PaperII.HighPathShowKey

/-!
# Writing a new real by a Boolean key

The main order is the ordinary chain. The selected side contains
the full chain and the opposite side is empty. Only the bits deciding
which side is selected depend on the generic real.
-/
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

namespace Path
variable (r : ℕ → Value P)

def coded : Moore.Tuple.Field → Value P
  | .domain _ => ⊤
  | .order i j => Value.const _ (i ≤ j)
  | .stored _ n d _ => decided (r n) d
  | .edge _ _ _ i j => Value.const _ (i ≤ j)

def key : PsiBool.Word P := fun α =>
  Function.extend Moore.Tuple.position (coded r) (fun _ => ⊥) (lev α)

theorem at_field (t : Moore.Tuple.Field) :
    unary (key r) [lv (Moore.Tuple.position t)] = coded r t := by
  change key r _ = _
  rw [key,lev_lv]
  exact Moore.Tuple.position.injective.extend_apply _ _ _

def line : Branches.Tree (Set.univ : Set I) :=
  Neutral.SinglePath.line _ fun _ _ _ _ => trivial

def empty : Branches.Tree (∅ : Set I) :=
  Neutral.SinglePath.line _ fun _ h _ _ => h

def answers (j : ℕ) (xs : List O) : Value P :=
  match j,xs with
  | 21,[x,y] | 23,[_,x,y] => fixedHeight line x y
  | 22,[_] | 25,[_,_] => ⊤
  | 24,[_,x,y] => fixedHeight empty x y
  | _,_ => ⊥

abbrev g := data ⊥ (unary (letters r)) (unary (key r)) answers

theorem fields (s t x y : Level) (n : ℕ) (d : Bool) :
    g r 27 [lv s] = ⊤ ∧ g r 28 [lv s,lv t] = Value.const _ (s ≤ t) ∧
    g r 29 [lv s,n,d.toNat,lv x] = decided (r n) d ∧
    g r 30 [lv s,n,d.toNat,lv x,lv y] = Value.const _ (x ≤ y) := by
  obtain ⟨a,b,c,e⟩ := field_values ⊥ (unary (letters r)) (unary (key r)) answers s t x y n d
  exact ⟨a.trans (at_field r (.domain s)),b.trans (at_field r (.order s t)),
    c.trans (at_field r (.stored s n d x)),e.trans (at_field r (.edge s n d x y))⟩

theorem branch (p : P) : BranchLaw line p (fun _ => ⊤) := by
  refine ⟨fun {_} _ i j _ _ => ?_,fun {_} _ i => ⟨_,le_rfl,⟨i,trivial⟩,rfl,trivial⟩⟩
  exact (le_total i j).imp (fun l => ⟨trivial,trivial,l⟩) (fun l => ⟨trivial,trivial,l⟩)

theorem paint (p : P) : PaintLaw empty p (fun _ _ => ⊥) :=
  ⟨fun {_} _ i => (i.property : False).elim,fun {_} _ i => (i.property : False).elim⟩

theorem main (p : P) : (PsiBool.main (g r)).atCond p := by
  apply (branch p).truth (h := fixedHeight line) (r := mainRel (g r))
  refine ⟨?_,fun {_} _ i j => fixedHeight_at _ i j _⟩
  intro q _ i j
  obtain ⟨a,b,_,_⟩ := fields r i j i j 0 true
  have c := (fields r j j i j 0 true).1
  simp only [mainRel,PsiBool.restrict,a,b,c]
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,e|e⟩ := h q le_rfl
    · exact ⟨trivial,trivial,(lv_inj e).le⟩
    exact ⟨trivial,trivial,e⟩
  rintro ⟨_,_,h⟩
  exact ⟨trivial,trivial,fun u _ => ⟨u,le_rfl,.inr h⟩⟩

theorem along_pos (n : ℕ) (d : Bool) (v : (decided (r n) d).atCond p) (i j : I) :
    (along (g r) n d.toNat (lv i) (lv j)).atCond p ↔ PsiBool.Rel line i j := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨q,_,e|e⟩ := h p le_rfl
    · exact ⟨trivial,trivial,(lv_inj e).le⟩
    obtain ⟨u,_,s,_,z⟩ := (some_at ..).mp e q le_rfl
    change (g r 30 [lv s,n,d.toNat,lv i,lv j]).atCond u at z
    rw [(fields r s s i j n d).2.2.2] at z
    exact ⟨trivial,trivial,z⟩
  rintro ⟨_,_,h⟩
  refine ⟨exO_at (lv_lt i) ⟨trivial,?_⟩,exO_at (lv_lt j) ⟨trivial,?_⟩,
    fun q _ => ⟨q,le_rfl,.inr (exO_at (lv_lt i) ⟨trivial,?_⟩)⟩⟩
  · rwa [(fields r i i i j n d).2.2.1]
  · rwa [(fields r j j j j n d).2.2.1]
  rw [(fields r i i i j n d).2.2.2]
  exact h

theorem along_neg (n : ℕ) (d : Bool) (v : (decided (r n) d).atCond p) (i j : I) :
    (along (g r) n (!d).toNat (lv i) (lv j)).atCond p ↔ PsiBool.Rel empty i j := by
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨q,l,s,_,e⟩ := (some_at ..).mp h p le_rfl
    change (g r 29 [lv s,n,(!d).toNat,lv i]).atCond q at e
    rw [(fields r s s i j n (!d)).2.2.1] at e
    cases d
    · exact (v q l e).elim
    exact (e q le_rfl (Value.down _ l v)).elim
  rintro ⟨u,_⟩
  exact (u : False).elim

theorem side (n : ℕ) (d : Bool) (p : P) (v : (decided (r n) d).atCond p) :
    (positive (g r) n d.toNat).atCond p ∧ (negative (g r) n (!d).toNat).atCond p := by
  exact ⟨(branch p).truth (r := along (g r) n d.toNat) (h := fixedHeight line)
      ⟨fun {_} l => along_pos r n d (Value.down _ l v),fun {_} _ i j => fixedHeight_at _ i j _⟩,
    (paint p).truth (r := along (g r) n (!d).toNat) (h := fixedHeight empty)
      ⟨fun {_} l => along_neg r n d (Value.down _ l v),fun {_} _ i j => fixedHeight_at _ i j _⟩⟩

theorem sides (p : P) : (PsiBool.sides (g r)).atCond p := by
  apply all_num.mpr
  intro n
  have e : g r 6 [n] = r n := congrArg r (number_nat n)
  rw [e]
  refine ⟨(imp_at ..).mpr ?_,(imp_at ..).mpr ?_⟩
  · intro q _ h
    simpa only [Value.inf_at,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
      using side r n true q h
  intro q _ h
  simpa only [Value.inf_at,Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
    using side r n false q h

theorem writes : Writes (key r) r :=
  fun p => ⟨p,le_rfl,answers,main r p,sides r p⟩

end Path

theorem psi {θ τ : Cardinal.{0}} [Nonempty P] (a : HighPath.Answers P θ)
    (o : Iteration.Outcome P θ τ) : Neutral.Boolean.Forces P Neutral.Logic.psi := by
  apply closed_psi o
  apply PsiBool.supply
  apply PsiBool.combine
  exact fun r _ h => ⟨_,reads a _ h,Path.writes r⟩

end Display

end
end PaperII.HighPath
