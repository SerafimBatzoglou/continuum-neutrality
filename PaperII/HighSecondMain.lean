import PaperII.HighSecondTrees

/-! # Reading the main relation through the six-tuple code -/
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

def rank : History → Level := Sum.elim Profile.ht Twig.len

def heights (T : Presentation P.F θ.ord) : Binary (Cond _ T) := fun i j =>
  Value.close fun p => ∃ x, (lev i,x) ∈ (roster p).data ∧ rank x = lev j

theorem height_at {i : Level} {x : History} (m : (i,x) ∈ (roster p).data) (j : Level) :
    (heights T (lv i) (lv j)).atCond p ↔ rank x = j := by
  constructor
  · intro h
    obtain ⟨q,l,y,u,e⟩ := h p le_rfl
    rw [lev_lv] at u e
    obtain rfl := (roster q).single (roster_mono l m) u
    exact e
  intro e q l
  rw [lev_lv,lev_lv]
  exact ⟨q,le_rfl,x,roster_mono l m,e⟩

abbrev env (T : Presentation P.F θ.ord) (W : PsiBool.Grid (Cond _ T))
    (w : PsiBool.Data (Cond _ T)) :=
  PsiBool.data ⊥ W (PsiBool.unary (key T)) w

def packed (T : Presentation P.F θ.ord) (f : Tuple.Field) := key T (lv (Tuple.position f))

theorem field (s t x y : Level) (n : ℕ) (d : Bool) :
    let g := env T W w
    g 27 [lv s] = packed T (.domain s) ∧
    g 28 [lv s,lv t] = packed T (.order s t) ∧
    g 29 [lv s,n,d.toNat,lv x] = packed T (.stored s n d x) ∧
    g 30 [lv s,n,d.toNat,lv x,lv y] = packed T (.edge s n d x y) :=
  PsiBool.field_values ⊥ W (PsiBool.unary (key T)) w s t x y n d

theorem putField {f : Tuple.Field} (h : (roster p).rows f) : (packed T f).atCond p :=
  key_at ((Tuple.mem_pack _ _).mpr h)

theorem getField {f : Tuple.Field} (h : (packed T f).atCond p) :
    ∃ q ≤ p, (roster q).rows f := by
  obtain ⟨q,l,a⟩ := h _ le_rfl
  rw [lev_lv] at a
  exact ⟨q,l,(Tuple.mem_pack _ _).mp a⟩

theorem mainGraph (T : Presentation P.F θ.ord) (W : PsiBool.Grid (Cond _ T))
    (w : PsiBool.Data (Cond _ T)) :
    (mainTree T).Graph (PsiBool.mainRel (env T W w)) (heights T) := by
  have dom (i : Level) : env T W w 27 [lv i] = packed T (.domain i) :=
    (field i i i i 0 true).1
  have rel (i j : Level) : env T W w 28 [lv i,lv j] = packed T (.order i j) :=
    (field i j i i 0 true).2.1
  constructor
  · rintro p i j ⟨u,_,c⟩
    obtain ⟨q,l,e|e⟩ := c p le_rfl
    · obtain rfl := lv_inj e
      simp only [dom] at u
      obtain ⟨s,m,x,h⟩ := getField u
      exact ⟨s,m,x,x,h,h,Profile.Below.refl _⟩
    simp only [rel] at e
    obtain ⟨s,m,h⟩ := getField e
    exact ⟨s,m.trans l,h⟩
  · intro p i j x y u v e
    refine ⟨?_,?_,fun q l => ⟨q,le_rfl,Or.inr ?_⟩⟩
    · simp only [dom]
      exact putField ⟨x,u⟩
    · simp only [dom]
      exact putField ⟨y,v⟩
    simp only [rel]
    exact putField ⟨x,y,(mainTree T).down l u,(mainTree T).down l v,e⟩
  exact fun {p i x} m j => height_at (p := p) (x := .inl x) m j

theorem mainBranch (p : Cond _ T) (W : PsiBool.Grid (Cond _ T))
    (w : PsiBool.Data (Cond _ T)) (a : Slot θ κ) :
    (PsiBool.branch (PsiBool.mainRel (env T W w)) (heights T) (path T a)).atCond p := by
  let g := mainGraph T W w
  apply g.branch_at
  · intro q _ i h
    apply Value.regular
    intro r l
    obtain ⟨s,k,x,m,_⟩ := tracking ((path T a _).down l h)
    exact ⟨s,k,g.write m m (Profile.Below.refl _)⟩
  · intro q _ i j x y m n b c
    obtain ⟨r,l,u,mu,bu⟩ := tracking b
    obtain ⟨s,k,v,mv,cv⟩ := tracking ((path T a _).down l c)
    obtain rfl := (mainTree T).single ((mainTree T).down l m) mu
    obtain rfl := (mainTree T).single ((mainTree T).down (k.trans l) n) mv
    have u := bu.down (state_mono k)
    exact (le_total x.ht y.ht).imp (u.compare cv) (cv.compare u)
  intro q _ i
  obtain ⟨s,l,j,x,m,tr,e⟩ := profile q a i
  exact ⟨s,l,j,x,m,e,tracked m tr⟩

end Program
end
end PaperII.HighSecond
