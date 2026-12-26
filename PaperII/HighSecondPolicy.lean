import PaperII.HighSecondLinked

/-! # Scheduled signals with a moving code and a closed first letter -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

structure Reader (Y : Type) [Preorder Y] where
  word : Y → O → Word → Prop
  dense : ∀ y δ, ∃ z ≤ y, ∃ u, word z δ u
  lower : ∀ {y z δ u}, z ≤ y → word y δ u → word z δ u
  sound : ∀ y, ∃ K t, Coding.Targets K t ∧ ∀ δ u, word y δ u → u = t δ

abbrev Lot (θ κ : Cardinal.{0}) (Y : Type) := Plan Object (Label θ κ Y)
abbrev Desk (θ κ : Cardinal.{0}) (Y : Type) := O → Signals Object (Label θ κ Y)
abbrev Store (θ κ : Cardinal.{0}) (Y : Type) :=
  Set (Prep (Site θ κ) Y) × Board (Site θ κ)

def initial : Option (Label θ κ Y) → Prep (Site θ κ) Y
  | some (.inr (.inl x)) => x
  | _ => ⊤

def board : Option (Label θ κ Y) → Board (Site θ κ)
  | some (.inr (.inr b)) => b
  | _ => ⊤

def pack (b : Board (Site θ κ)) : Option (Label θ κ Y) := some (.inr (.inr b))

omit [Preorder Y] [OrderTop Y] in
theorem unpack (b : Board (Site θ κ)) : board (pack b : Option (Label θ κ Y)) = b := rfl

def basis (θ κ : Cardinal.{0}) (Y : Type) [Preorder Y] [OrderTop Y] :
    Skeleton Object (Label θ κ Y) (Store θ κ Y) where
  toFrame := frame
  shape := Skolem.Node frame cut
  value k d := if k = 1 then (Iic (initial d),⊤) else (⊤,board d)
  blank k := by
    split
    · change (Iic (⊤ : Prep (Site θ κ) Y), (⊤ : Board _)) = (⊤,⊤)
      rw [Iic_top]
      rfl
    rfl

theorem initial_le (d e : Option (Label θ κ Y)) :
    (basis θ κ Y).value 1 d ≤ (basis θ κ Y).value 1 e ↔ initial d ≤ initial e := by
  change (if (1 : O) = 1 then (Iic (initial d),⊤) else (⊤,board d)) ≤
    (if (1 : O) = 1 then (Iic (initial e),⊤) else (⊤,board e)) ↔ _
  rw [ite_eq_left rfl,ite_eq_left rfl]
  exact ⟨fun h => h.1 (mem_Iic.mpr le_rfl),fun h => ⟨fun _ m => mem_Iic.mpr ((mem_Iic.mp m).trans h),le_rfl⟩⟩

theorem board_le (pos : 1 ≤ i) (d e : Option (Label θ κ Y)) :
    (basis θ κ Y).value (Order.succ i) d ≤ (basis θ κ Y).value (Order.succ i) e ↔
      board d ≤ board e := by
  have ne := (pos.trans_lt (Order.lt_succ i)).ne'
  simp only [basis,ite_eq_right ne]
  exact ⟨fun h => h.2,fun h => ⟨le_rfl,h⟩⟩

def start (p : Lot θ κ Y) := initial (p.data 1).block

theorem start_mono (pos : 1 ≤ i) {p q : Lot θ κ Y}
    (l : (basis θ κ Y).before (Order.succ i) q p) : start q ≤ start p :=
  (initial_le _ _).mp (l _ (pos.trans_lt (Order.lt_succ _))).2.2

def point (i : O) (x : Set Object) : Set (cuts i).c.ToType :=
  {j | frame.obj j.toOrd.val ∈ x}

variable {D E : Desk θ κ Y} (R : Presentation ((basis θ κ Y).language D) i)
    (b : Manual (Cond _ R) (Index κ))

def vote (p : Lot θ κ Y) (x : Index κ × ℕ) (d : Bool) :=
  ∃ q : Cond _ R, (basis θ κ Y).before (Order.succ i) p q.plan ∧ Relative.votes b.book q x d

theorem vote_plan (p : Cond _ R) (x : Index κ × ℕ) (d : Bool) :
    vote R b p.plan x d ↔ Relative.votes b.book p x d := by
  constructor
  · rintro ⟨q,l,h⟩
    exact (Relative.votes_ok b.book).down
      (show p ≤ q from ((basis θ κ Y).through D i _ _).mpr l) h
  exact fun h => ⟨p,(basis θ κ Y).refl _ _,h⟩

def fits (d : Option (Label θ κ Y)) (p : Lot θ κ Y) :=
  ∀ a ∈ (board d).data, clock a.1 = i ∧ Seen (start p).tree a ∧
    (i = 1 ∨ vote R b p a.1.2 a.2.1)

theorem fits_mono (pos : 1 ≤ i) {p q : Lot θ κ Y} {d}
    (l : (basis θ κ Y).before (Order.succ i) q p) (h : fits R b d p) : fits R b d q := by
  intro a m
  obtain ⟨e,w,n⟩ := h _ m
  refine ⟨e,Seen.lower (start_mono pos l).2 w,n.imp_right ?_⟩
  rintro ⟨r,h,u⟩
  exact ⟨r,(basis θ κ Y).trans l h,u⟩

def trial (r : Reader Y) (j : Index κ) (y x : Set Object) (p : Lot θ κ Y) :=
  ∃ u, r.word (start p).aux (frame.height y) u ∧
    (marks (basis θ κ Y) R (b.catalog j) p).Yes (cuts i).a (cuts i).b (cuts i).hc
      (point i x) (point i y) u

theorem fits_nil (p : Lot θ κ Y) : fits R b none p :=
  fun _ m => (Finset.notMem_empty _ m).elim

def signals (r : Reader Y) : Signals Object (Label θ κ Y) where
  named := Sum.elim (fun j => Ladder (b.catalog j)) (fun _ => False)
  test := Sum.elim (trial R b r) (fun _ _ _ _ => False)
  accepts := fits R b
  nil := fits_nil R b

def quiet (θ κ : Cardinal.{0}) (Y : Type) : Signals Object (Label θ κ Y) :=
  ⟨fun _ => False,fun _ _ _ _ => False,fun _ _ => True,fun _ => trivial⟩

theorem stable (r : Reader Y) (h : ∀ j ≤ i, D j = E j) :
    signals R b r = signals ((basis θ κ Y).adjust h R) ((basis θ κ Y).shift h R b) r := by
  let S := basis θ κ Y
  have eq : (fun j => Ladder (b.catalog j)) =
      (fun j => Ladder ((S.shift h R b).catalog j)) :=
    funext fun j => propext (S.shift_ladder h R b j).symm
  have same : (fun j => marks S R (b.catalog j)) =
      (fun j => marks S (S.adjust h R) ((S.shift h R b).catalog j)) :=
    funext fun j => marks_adjust S R h (b.catalog j)
  have test : trial R b r = trial (S.adjust h R) (S.shift h R b) r := by
    funext j y x p
    unfold trial
    rw [show marks (basis θ κ Y) R (b.catalog j) = _ from congrFun same j]
  have v : vote R b = vote (S.adjust h R) (S.shift h R b) := by
    funext p x e
    apply propext
    cases e
    · constructor
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
      · rintro ⟨q,m,n⟩
        refine ⟨⟨q.val⟩,m,?_⟩
        exact fun z l hz => n ⟨z.val⟩ l hz
    exact ⟨fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩,fun ⟨q,m,n⟩ => ⟨⟨q.val⟩,m,n⟩⟩
  unfold signals
  rw [Signals.mk.injEq]
  refine ⟨by rw [eq],by rw [test],?_⟩
  unfold fits
  rw [v]

def policy (θ κ : Cardinal.{0}) (r : Reader Y) : (basis θ κ Y).Policy κ where
  apply i _ R b := if i = 0 then quiet θ κ Y else signals R b r
  stable i _ _ h R b := by rw [stable R b r h]

end
end PaperII.HighSecond
