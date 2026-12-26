import PaperII.HighSecondMain

/-! # Reading the two side relations along a Boolean path -/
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

variable {a : Slot θ κ} {W : PsiBool.Grid (Cond _ T)} {w : PsiBool.Data (Cond _ T)}

variable (pathEq : ∀ i : Level, env T W w 22 [lv i] = path T a (lv i))

theorem fieldStored (s i : Level) (n : ℕ) (d : Bool) :
    env T W w 29 [lv s,n,d.toNat,lv i] = packed T (.stored s n d i) :=
  (field s s i i n d).2.2.1

theorem fieldEdge (s i j : Level) (n : ℕ) (d : Bool) :
    env T W w 30 [lv s,n,d.toNat,lv i,lv j] = packed T (.edge s n d i j) :=
  (field s s i j n d).2.2.2

include pathEq

theorem readStored {n : ℕ} {d : Bool} {i : Level}
    (h : (PsiBool.exO ω₁ (fun s => env T W w 22 [s] ⊓
      env T W w 29 [s,n,d.toNat,lv i])).atCond p) :
    ∃ q ≤ p, ∃ x, (sideTree T (pin a (n,d))).label q i x := by
  obtain ⟨r,l,s,u,b⟩ := (some_at ..).mp h p le_rfl
  change (env T W w 22 [lv s]).atCond r at u
  rw [pathEq] at u
  change (env T W w 29 [lv s,n,d.toNat,lv i]).atCond r at b
  rw [fieldStored] at b
  obtain ⟨t,k,x,m,tr⟩ := tracking u
  obtain ⟨q,g,y,z,my,mz,mem⟩ := getField ((packed _ _).down k b)
  obtain rfl := (mainTree T).single ((mainTree T).down g m) my
  exact ⟨q,g.trans (k.trans l),z,mz,tr.down (state_mono g) _ _ mem⟩

theorem readEdge {n : ℕ} {d : Bool} {i j : Level}
    (h : (PsiBool.exO ω₁ (fun s => env T W w 22 [s] ⊓
      env T W w 30 [s,n,d.toNat,lv i,lv j])).atCond p) :
    ∃ q ≤ p, ∃ x y, (sideTree T (pin a (n,d))).label q i x ∧
      (sideTree T (pin a (n,d))).label q j y ∧ x.Same y := by
  obtain ⟨r,l,s,u,b⟩ := (some_at ..).mp h p le_rfl
  change (env T W w 22 [lv s]).atCond r at u
  rw [pathEq] at u
  change (env T W w 30 [lv s,n,d.toNat,lv i,lv j]).atCond r at b
  rw [fieldEdge] at b
  obtain ⟨t,k,x,m,tr⟩ := tracking u
  obtain ⟨q,g,y,z,v,my,mz,mv,e,f,hz⟩ := getField ((packed _ _).down k b)
  obtain rfl := (mainTree T).single ((mainTree T).down g m) my
  have below := tr.down (state_mono g)
  exact ⟨q,g.trans (k.trans l),z,v,⟨mz,below _ _ e⟩,⟨mv,below _ _ f⟩,hz⟩

theorem sideGraph (n : ℕ) (d : Bool) :
    (sideTree T (pin a (n,d))).Graph (PsiBool.along (env T W w) n d.toNat) (heights T) := by
  let B := sideTree T (pin a (n,d))
  constructor
  · rintro p i j ⟨u,_,c⟩
    obtain ⟨q,l,e|e⟩ := c p le_rfl
    · obtain rfl := lv_inj e
      obtain ⟨s,m,x,h⟩ := readStored pathEq (n := n) (d := d) (i := i) u
      exact ⟨s,m,x,x,h,h,Twig.Same.refl _⟩
    obtain ⟨s,m,h⟩ := readEdge pathEq (n := n) (d := d) (i := i) (j := j) e
    exact ⟨s,m.trans l,h⟩
  · intro p i j x y u v e
    apply Value.regular
    intro q l
    obtain ⟨r,k,s,t,m,tr,eq⟩ := profile q a y.len
    have rx := B.down (k.trans l) u
    have ry := B.down (k.trans l) v
    have yes : (env T W w 22 [lv s]).atCond r := by
      rw [pathEq]
      exact tracked m tr
    have sx := tr.stored (k := (n,d)) rx.2 ((show x.Same y from e).1.trans_eq eq.symm)
    have sy := tr.stored (k := (n,d)) ry.2 eq.ge
    have a₁ : (env T W w 29 [lv s,n,d.toNat,lv i]).atCond r := by
      rw [fieldStored]
      exact putField ⟨t,x,m,rx.1,sx⟩
    have a₂ : (env T W w 29 [lv s,n,d.toNat,lv j]).atCond r := by
      rw [fieldStored]
      exact putField ⟨t,y,m,ry.1,sy⟩
    have a₃ : (env T W w 30 [lv s,n,d.toNat,lv i,lv j]).atCond r := by
      rw [fieldEdge]
      exact putField ⟨t,x,y,m,rx.1,ry.1,sx,sy,e⟩
    refine ⟨r,k,exO_at (lv_lt s) ⟨yes,a₁⟩,exO_at (lv_lt s) ⟨yes,a₂⟩,?_⟩
    intro z b
    exact ⟨z,le_rfl,Or.inr (exO_at (lv_lt s) ⟨Value.down _ b yes,Value.down _ b a₃⟩)⟩
  exact fun {p i x} m j => height_at (p := p) (x := .inr x) m.1 j

end Program
end
end PaperII.HighSecond
