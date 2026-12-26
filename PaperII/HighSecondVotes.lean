import PaperII.HighSecondFresh

/-! # Exact votes for the projected word and direct Boolean witnesses -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Moore.PsiBool (lv lev lv_lt lv_lev)
open Moore.Reading
open Ordinal

namespace Program
open Continuum (Value)
open Continuum.Value (some_at imp_at)
open Moore.PsiBool (lv_inj lv_ord lev_lv exO_at Binary)
variable {P : Program θ κ Registry} {T : Presentation P.F θ.ord} {p q : Cond _ T}

namespace Page
open Continuum.BooleanTest (pull)
open Moore.PsiBool (decided number number_nat)
variable {i : O} (A : Page P i) (hi : i < θ.ord) (strict : 1 < i)
  (π : Restriction T A.R) (l : Index κ) {n : ℕ} {d : Bool}

abbrev slot (hi : i < θ.ord) (l : Index κ) : Slot θ κ := (ToType.mk ⟨i,hi⟩,l)

theorem time (n : ℕ) : clock (site (slot hi l) n) = i := by
  simp [clock,site,ToType.toOrd]

abbrev real (n : ℕ) := pull π.map (A.b.book l n)

theorem vote_iff (p : Cond _ T) (n : ℕ) (d : Bool) :
    vote A.R A.b p.plan (l,n) d ↔ (decided (real A π l n) d).atCond p := by
  let H := basis θ κ Registry
  have e : vote A.R A.b p.plan (l,n) d ↔ vote A.R A.b (π.map.proj p).plan (l,n) d := by
    constructor
    · rintro ⟨q,k,h⟩
      exact ⟨q,H.trans ((H.through P.M _ _ _).mp (π.down p)) k,h⟩
    rintro ⟨q,k,h⟩
    exact ⟨q,H.trans ((H.through P.M _ _ _).mp (π.up p)) k,h⟩
  rw [e,vote_plan]
  cases d
  · constructor
    · intro h q l e
      exact h _ (π.map.mono l) e
    intro h q k u
    obtain ⟨r,a,c⟩ := π.map.lift p q k
    exact h r a ((A.b.book l n).down c u)
  rfl

theorem same_side {B : Type} [Preorder B] {r : Value B} {p : B} {e : Bool}
    (h : (decided r d).atCond p) (g : (decided r e).atCond p) : d = e := by
  cases d <;> cases e
  · rfl
  · exact (h _ le_rfl g).elim
  · exact (g _ le_rfl h).elim
  rfl

include strict in
theorem fixed (v : (decided (real A π l n) d).atCond p) :
    Board.Fixed (active i p) (site (slot hi l) n) d := by
  intro w m e
  have h := (A.valid hi p w m).2.2
  rw [e] at h
  exact same_side ((A.vote_iff π l p n w.2.1).mp (h.resolve_left strict.ne')) v

def reaches (hi : i < θ.ord) (l : Index κ) (n : ℕ) (p : Cond _ T) (j : Level) : Prop :=
  ∃ x d y, (j,Sum.inr x) ∈ (roster p).data ∧
    (site (slot hi l) n,d,Mark.branch y) ∈ (active i p).data ∧ x.Same y

def tinted (hi : i < θ.ord) (l : Index κ) (n : ℕ) (p : Cond _ T) (j : Level) (k : ℕ) : Prop :=
  ∃ x d, (j,Sum.inr x) ∈ (roster p).data ∧
    (site (slot hi l) n,d,Mark.paint x k) ∈ (active i p).data

abbrev line (T : Presentation P.F θ.ord) (hi : i < θ.ord) (l : Index κ) (n : ℕ)
    (j : O) : Value (Cond _ T) := Value.close fun p => reaches hi l n p (lev j)

abbrev tint (T : Presentation P.F θ.ord) (hi : i < θ.ord) (l : Index κ) (n : ℕ)
    (j k : O) : Value (Cond _ T) := Value.close fun p => tinted hi l n p (lev j) (number k)

include A

theorem line_at {j : Level} (h : reaches hi l n p j) : (line T hi l n (lv j)).atCond p := by
  obtain ⟨x,d,y,m,w,b⟩ := h
  intro q k
  rw [lev_lv]
  exact ⟨q,le_rfl,x,d,y,roster_mono k m,A.active_mono hi k w,b⟩

theorem tint_at {j : Level} {k : ℕ} (h : tinted hi l n p j k) :
    (tint T hi l n (lv j) k).atCond p := by
  obtain ⟨x,d,m,w⟩ := h
  intro q u
  rw [lev_lv,number_nat]
  exact ⟨q,le_rfl,x,d,roster_mono u m,A.active_mono hi u w⟩

include strict

theorem line_get {j : Level} (v : (decided (real A π l n) d).atCond p)
    (a : (line T hi l n (lv j)).atCond p) :
    ∃ q ≤ p, ∃ x y, (sideTree T (pin (slot hi l) (n,d))).label q j x ∧
      (site (slot hi l) n,d,Mark.branch y) ∈ (active i q).data ∧ x.Same y := by
  obtain ⟨q,k,h⟩ := a p le_rfl
  rw [lev_lv] at h
  obtain ⟨x,e,y,m,w,b⟩ := h
  have eq : e = d := A.fixed hi strict π l ((decided _ _).down k v) _ w rfl
  subst e
  have near : y.Near (state q (pin (slot hi l) (n,d))) := (A.valid hi q _ w).2.1
  exact ⟨q,k,x,y,⟨m,b.near.trans near⟩,w,b⟩

theorem tint_get {j : Level} {k : ℕ} (v : (decided (real A π l n) d).atCond p)
    (a : (tint T hi l n (lv j) k).atCond p) :
    ∃ q ≤ p, ∃ x, (j,Sum.inr x) ∈ (roster q).data ∧
      (site (slot hi l) n,d,Mark.paint x k) ∈ (active i q).data := by
  obtain ⟨q,u,h⟩ := a p le_rfl
  rw [lev_lv,number_nat] at h
  obtain ⟨x,e,m,w⟩ := h
  have eq : e = d := A.fixed hi strict π l ((decided _ _).down u v) _ w rfl
  subst e
  exact ⟨q,u,x,m,w⟩

end Page
end Program
end
end PaperII.HighSecond
