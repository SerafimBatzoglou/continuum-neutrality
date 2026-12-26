import PaperII.HighSecondProgram

/-! # The successor chain condition and transfer of block compatibility -/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

theorem joined {p q : Board X} {h : Continuum.Compatible p q} {x}
    (m : x ∈ (Packet.join p q h).data) : x ∈ p.data ∨ x ∈ q.data :=
  Finset.mem_union.mp m

namespace Program
variable {P : Program θ κ Y}

/-- A manual actually chosen by the recursion. -/
structure Page (P : Program θ κ Y) (i : O) where
  pos : 1 ≤ i
  R : Presentation P.F i
  b : Manual (Cond _ R) (Index κ)
  eq : P.M (Order.succ i) = signals R b P.reader

namespace Page
variable (A : P.Page i) {p q r : Lot θ κ Y} {d e : Option (Label θ κ Y)}

theorem decode (h : P.F.allowed (Order.succ i) {p} d) : fits A.R A.b d p := by
  rcases h with (m|m)|⟨z,⟨x,m,h⟩,hz⟩
  · rw [m]
    exact fits_nil _ _ _
  · exact ((singleton_nonempty _).ne_empty m).elim
  rw [A.eq] at hz
  obtain rfl := mem_singleton_iff.mp m
  exact fits_mono _ _ A.pos h hz

theorem decodes (hp : Good P.F (Order.succ i) p) :
    fits A.R A.b (p.data (Order.succ i)).block p :=
  A.decode (hp.valid _ le_rfl _ ((basis θ κ Y).sat_self _ _)).1

theorem smaller (u : Through P.F i r p) (a : fits A.R A.b d p) : fits A.R A.b d r :=
  fits_mono _ _ A.pos (((basis θ κ Y).through P.M _ _ _).mp u) a

theorem join (a : fits A.R A.b d p) (b : fits A.R A.b e q)
    (u : Through P.F i r p) (v : Through P.F i r q)
    (h : Continuum.Compatible (board d) (board e)) :
    ∃ x, (P.M (Order.succ i)).accepts x r ∧
      (basis θ κ Y).value (Order.succ i) x ≤ (basis θ κ Y).value (Order.succ i) d ∧
      (basis θ κ Y).value (Order.succ i) x ≤ (basis θ κ Y).value (Order.succ i) e := by
  refine ⟨pack (Packet.join _ _ h),?_,(board_le A.pos _ _).mpr (Packet.join_left _ _ h),
    (board_le A.pos _ _).mpr (Packet.join_right _ _ h)⟩
  rw [A.eq]
  intro x hx
  exact (joined (h := h) hx).elim (A.smaller u a x) (A.smaller v b x)

def letter : Letter (basis θ κ Y) P.M P.beginStep.diagrams Mark.link clock A.R where
  read := board
  now _ hp x m := (A.decodes hp x m).1
  known _ _ hp h x m := (A.smaller h (A.decodes hp) x m).2.1
  merge _ _ _ hp hq u v := A.join (A.decodes hp) (A.decodes hq) u v

include A in
theorem block (cc : CC P.F i (a i)) : BlockCC P.F i (a (Order.succ i)) := by
  intro I big p hp f hf
  obtain ⟨t,ht,thin⟩ := board_linked _ big (board ∘ f)
  obtain ⟨u,v,ne,r,hr,ru,rv⟩ := cc t ((increasing_a (Order.lt_succ _)).le.trans ht)
    (fun j => p j) (fun j => hp j)
  have diff : u.val ≠ v.val := fun e => ne (Subtype.ext e)
  have ok (x) := A.decode (hf x _ ((basis θ κ Y).sat_self _ _))
  obtain ⟨b,h,k⟩ := A.join (ok u) (ok v) ru rv (thin _ u.property _ v.property diff)
  exact ⟨u,v,diff,r,hr,ru,rv,b,fun _ w => ⟨Or.inr ⟨r,w,h⟩,k⟩⟩

end Page

variable (P)
theorem block_zero (cc : CC P.F 0 (a 0)) : BlockCC P.F 0 (a 1) := by
  intro I big p hp f _
  obtain ⟨t,ht,thin⟩ := Prep.linked_set _ big P.size (initial ∘ f)
  obtain ⟨u,v,ne,r,hr,ru,rv⟩ := cc t ((increasing_a zero_lt_one).le.trans ht)
    (fun j => p j) (fun j => hp j)
  have diff : u.val ≠ v.val := fun e => ne (Subtype.ext e)
  obtain ⟨y,l,m⟩ := thin _ u.property _ v.property diff
  have eq : Order.succ (0 : O) = 1 := by simp
  rw [eq]
  exact ⟨u,v,diff,r,hr,ru,rv,some (.inr (.inl y)),fun w _ =>
    ⟨P.all_one _ w,(initial_le _ _).mpr l,(initial_le _ _).mpr m⟩⟩

theorem blocks (j : O) (hj : Order.succ j < θ.ord) (cc : CC P.F j (a j)) :
    BlockCC P.F j (a (Order.succ j)) := by
  by_cases h : j = 0
  · subst j
    simpa using P.block_zero cc
  have l : 1 ≤ j := by simpa using (Order.succ_le_of_lt (pos_of_ne_zero h))
  obtain ⟨R,b,e,_⟩ := P.obtainManual ((Order.lt_succ _).trans hj) l False False.elim
  exact Page.block ⟨l,R,b,e⟩ cc

theorem chain : (∀ j < θ.ord, CC P.F j (a j)) ∧ CC P.F θ.ord θ :=
  iterate_cc _ P.pers P.h.regular P.h.large P.h.powers a increasing_a.monotone
    (P.interpretation.small P.h) P.blocks

end Program
end
end PaperII.HighSecond
