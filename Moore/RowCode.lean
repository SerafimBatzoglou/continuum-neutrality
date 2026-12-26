import Moore.Builder
import Moore.Pins

/-!
The label for a ladder comparison denotes a positive set of prefix
conditions. Four finite decisions suffice for each oscillation test.
-/
namespace Moore.Iteration
open Traces Set Ordinal Cardinal Moore.Reading
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
variable (S : Skeleton A L B) {D E : O → Signals A L} {i : O}
  (R : Presentation (S.language D) i)

def marks (t : Table (Cond _ R)) (p : Plan A L) : Mark :=
  fun δ n ξ => ∃ (x y : Mu), x.toOrd.val = δ ∧ y.toOrd.val = ξ ∧
    ∃ q : Cond _ R, S.before (Order.succ i) p q.plan ∧ (t (x,n,y)).atCond q

theorem marks_down (t : Table (Cond _ R)) {p q : Plan A L} (e : S.before (Order.succ i) p q) :
    marks S R t q ≤ marks S R t p := by
  rintro δ n ξ ⟨x,y,hx,hy,r,u,h⟩
  exact ⟨x,y,hx,hy,r,S.trans e u,h⟩

theorem marks_adjust (h : ∀ j ≤ i, D j = E j) (t : Table (Cond _ R)) :
    marks S R t = marks S (S.adjust h R)
      (fun a => Continuum.BooleanTest.pull (S.forth h R) (t a)) := by
  funext p δ n ξ
  apply propext
  constructor
  · rintro ⟨x,y,hx,hy,q,le,tq⟩
    exact ⟨x,y,hx,hy,⟨q.val⟩,le,tq⟩
  · rintro ⟨x,y,hx,hy,q,le,tq⟩
    exact ⟨x,y,hx,hy,⟨q.val⟩,le,tq⟩

abbrev imageOf (G : Set (Cond _ R)) := Cond.plan '' G

theorem directed_image {G : Set (Cond _ R)} (ne : G.Nonempty) (dir : DirectedOn (· ≥ ·) G) :
    S.Directed D i (imageOf S R G) := by
  refine ⟨ne.image _,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩; exact q.good
  · rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
    obtain ⟨s,hs,sq,sr⟩ := dir _ hq _ hr
    exact ⟨_,mem_image_of_mem _ hs,(S.through D i _ _).mp sq,(S.through D i _ _).mp sr⟩

def upwards (G : Set (Cond _ R)) := {p | S.Sat (Order.succ i) (imageOf S R G) p}

theorem muPoint {δ : O} (lt : δ < ω₁) : ∃ x : Mu, x.toOrd.val = δ :=
  ⟨ToType.mk ⟨δ,lt.trans_eq (ord_aleph 1).symm⟩,by simp [ToType.toOrd]⟩

theorem marks_read {G : Set (Cond _ R)} (dir : DirectedOn (· ≥ ·) G)
    {t : Table (Cond _ R)} {C : LadderTable} (ev : Log.TableMatches G C (decisions t)) :
    Mark.Reads (upwards S R G) (marks S R t) C := by
  constructor
  · rintro p ⟨_,⟨x,hx,rfl⟩,xp⟩ q ⟨_,⟨y,hy,rfl⟩,yq⟩
    obtain ⟨z,hz,zx,zy⟩ := dir _ hx _ hy
    exact ⟨z.plan,⟨_,mem_image_of_mem _ hz,S.refl _ _⟩,
      marks_down S R t (S.trans ((S.through D _ _ _).mp zx) xp),
      marks_down S R t (S.trans ((S.through D _ _ _).mp zy) yq)⟩
  · rintro p ⟨_,⟨q,hq,rfl⟩,qp⟩ δ _ ok n ξ ⟨x,y,hx,hy,v,pv,hv⟩
    subst δ ξ
    have le : q ≤ v := (S.through D _ _ _).mpr (S.trans qp pv)
    exact (ev x (ladder_limit ok) n y).mpr ⟨q,hq,(t _).down le hv⟩
  · intro δ lt ok n
    obtain ⟨x,rfl⟩ := muPoint lt
    obtain ⟨y,e⟩ := muPoint ((ok.2.1 n).trans lt)
    obtain ⟨q,hq,tq⟩ := (ev x (ladder_limit ok) n y).mp e.symm
    exact ⟨q.plan,⟨_,mem_image_of_mem _ hq,S.refl _ _⟩,x,y,rfl,e,q,S.refl _ _,tq⟩

theorem read_signal {G : Set (Cond _ R)} (dir : DirectedOn (· ≥ ·) G)
    {t : Table (Cond _ R)} {C : LadderTable} (ev : Log.TableMatches G C (decisions t))
    {a b c : O} {X Y : Set c.ToType} (hc : ω₁ < c)
    (cnt : Y.Countable) (pair : PairOK C a b X Y) (u : Word) :
    S.Positive (Order.succ i) (imageOf S R G)
      (fun p => Mark.Yes (marks S R t p) a b hc X Y u) ↔ Pass C a b hc X Y u :=
  ((marks_read S R dir ev).pass_iff cnt hc pair u).symm
end
end Moore.Iteration
