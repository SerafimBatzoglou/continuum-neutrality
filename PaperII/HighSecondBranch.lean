import PaperII.HighSecondVotes

/-! # Cofinal branch and specialization on opposite sides -/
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

include strict

theorem line_full (v : (decided (real A π l n) d).atCond p) (u : Level) :
    ∃ q ≤ p, ∃ j x, (sideTree T (pin (slot hi l) (n,d))).label q j x ∧ x.len = u ∧
      (line T hi l n (lv j)).atCond q := by
  let a := site (slot hi l) n
  obtain ⟨r,h,_,g⟩ := (start p.plan).grow {a} u
  obtain ⟨q,k,e⟩ := install (p := p) h
  have high : u < (state q (a,d)).len := by
    rw [state,e]
    exact (g (a,d) (Finset.mem_singleton_self _)).2
  have vote := (decided _ _).down k v
  obtain ⟨y,m,b,c⟩ := Board.tip (A.fixed hi strict π l vote)
    (s := state q) (fun w mw => (A.valid hi q _ mw).2.1)
  have y₀ : u ≤ y.len := high.le.trans_eq b.symm
  obtain ⟨s,qs,f⟩ := A.issue hi q _ c (time hi l n) m
    (Or.inr ((A.vote_iff π l q n d).mpr vote))
  have hit : (a,d,Mark.branch y) ∈ (active i s).data := by
    rw [f]
    exact (added c).mpr (Or.inl rfl)
  obtain ⟨t,st,j,mt⟩ := label s (Sum.inr (y.take u))
  have same := Twig.take_same y₀
  have seen := same.near.trans (m.trans (state_mono (st.trans qs) _))
  exact ⟨t,st.trans (qs.trans k),j,y.take u,⟨mt,seen⟩,rfl,
    A.line_at hi l ⟨_,d,y,mt,A.active_mono hi st hit,same⟩⟩

theorem tint_full (v : (decided (real A π l n) d).atCond p) {j : Level} {x : Twig}
    (m : (sideTree T (pin (slot hi l) (n,!d))).label p j x) :
    ∃ q ≤ p, ∃ k : ℕ, (tint T hi l n (lv j) k).atCond q := by
  let a := site (slot hi l) n
  by_cases ex : ∃ k, (a,d,Mark.paint x k) ∈ (active i p).data
  · obtain ⟨k,g⟩ := ex
    exact ⟨p,le_rfl,k,A.tint_at hi l ⟨x,d,m.1,g⟩⟩
  obtain ⟨k,c⟩ := Board.fresh (A.fixed hi strict π l v) x ex
  obtain ⟨q,b,f⟩ := A.issue hi p _ c (time hi l n) m.2
    (Or.inr ((A.vote_iff π l p n d).mpr v))
  have hit : (a,d,Mark.paint x k) ∈ (active i q).data := by
    rw [f]
    exact (added c).mpr (Or.inl rfl)
  exact ⟨q,b,k,A.tint_at hi l ⟨x,d,roster_mono b m.1,hit⟩⟩

theorem branch {r : Binary (Cond _ T)}
    (g : (sideTree T (pin (slot hi l) (n,d))).Graph r (heights T))
    (v : (decided (real A π l n) d).atCond p) :
    (PsiBool.branch r (heights T) (line T hi l n)).atCond p := by
  let B := sideTree T (pin (slot hi l) (n,d))
  apply g.branch_at
  · intro q k j b
    apply Value.regular
    intro t u
    obtain ⟨s,z,x,_,m,_⟩ := A.line_get hi strict π l ((decided _ _).down (u.trans k) v)
      ((line _ _ _ _ _).down u b)
    exact ⟨s,z,g.write m m (Twig.Same.refl _)⟩
  · intro q k j a x y mx my b c
    have u := (decided _ _).down k v
    obtain ⟨s,z,x',f,m,w,e⟩ := A.line_get hi strict π l u b
    obtain ⟨t,o,y',g,h,r,a⟩ := A.line_get hi strict π l ((decided _ _).down z u)
      ((line _ _ _ _ _).down z c)
    obtain rfl := B.single (B.down z mx) m
    obtain rfl := B.single (B.down (o.trans z) my) h
    have pair := Board.line (b := active i t) (A.active_mono hi o w) r
    rcases pair with l|l
    · exact (le_total x.len y.len).imp ((e.trans l).of_top a) (a.of_top (e.trans l))
    exact (le_total x.len y.len).imp (e.of_top (a.trans l)) ((a.trans l).of_top e)
  exact fun k => A.line_full hi strict π l ((decided _ _).down k v)

theorem specialize {r : Binary (Cond _ T)}
    (g : (sideTree T (pin (slot hi l) (n,!d))).Graph r (heights T))
    (v : (decided (real A π l n) d).atCond p) :
    (PsiBool.specialize r (heights T) (tint T hi l n)).atCond p := by
  apply g.special_at
  · exact fun k => A.tint_full hi strict π l ((decided _ _).down k v)
  intro q k j a x y mx my e m b c
  have u := (decided _ _).down k v
  obtain ⟨s,z,x',o,w⟩ := A.tint_get hi strict π l u b
  obtain ⟨t,h,y',g,r⟩ := A.tint_get hi strict π l ((decided _ _).down z u)
    ((tint _ _ _ _ _ _).down z c)
  obtain rfl := Sum.inr.inj ((roster s).single (roster_mono z mx.1) o)
  obtain rfl := Sum.inr.inj ((roster t).single (roster_mono (h.trans z) my.1) g)
  have eq := Board.color (b := active i t) (A.active_mono hi h w) r e
  subst y
  exact (roster q).inj mx.1 my.1

end Page
end Program
end
end PaperII.HighSecond
