import Moore.Template
import Moore.Wide

/-!
Reading in the last universe. Values of ladder tables away from the
nonzero countable limit ordinals can be discarded. The name of the key
is not a parameter of the two assertions.
-/
namespace Moore
open Ordinal Cardinal Reading Branches Set

def SameLadders (C D : LadderTable) : Prop :=
  ∀ δ < ω₁, Order.IsSuccLimit δ → C δ = D δ

theorem ladder_limit {C : LadderTable} {δ : Ordinal.{0}} (h : LadderAt C δ) :
    Order.IsSuccLimit δ := by
  rw [Order.isSuccLimit_iff_of_orderBot,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨ne_bot_of_gt (h.2.1 0),?_⟩
  intro α lt
  obtain ⟨n,hn⟩ := h.2.2 _ lt
  exact (Order.succ_le_of_lt (hn.trans_lt (h.1 (Nat.lt_succ_self n)))).trans_lt (h.2.1 _)

theorem count_cut {c : Ordinal.{0}} {Y : Set c.ToType} (hc : Y.Countable)
    (k : Ordinal.{0}) : otp Y k < ω₁ := by
  have small := (hc.mono (show proj Y k ⊆ Y from fun _ h => h.1)).to_subtype
  refine lt_of_lt_of_eq (Cardinal.lt_ord.mpr ?_) (ord_aleph 1)
  exact (show (otp Y k).card = #↥(proj Y k) from card_type _).trans_lt
    (lt_aleph_one_iff.mpr mk_le_aleph0)

theorem transfer {C D : LadderTable} (same : SameLadders C D)
    {a b c : Ordinal.{0}} {hc : ω₁ < c} {Y : Set c.ToType} (cnt : Y.Countable)
    {X : Set c.ToType} (h : PairOK C a b X Y) (u : Word) :
    Pass C a b hc X Y u ↔ Pass D a b hc X Y u := by
  have e₁ := same _ (count_cut cnt _) (ladder_limit h.ladder)
  have e₂ := same _ (count_cut cnt _) (ladder_limit h.firstL)
  have e₃ := same _ (count_cut cnt _) (ladder_limit h.secondL)
  have e₄ := same _ (count_cut cnt _) (ladder_limit h.thirdL)
  simp only [Pass, oscillation, imageHeights,e₁,e₂,e₃,e₄]

namespace Successor.Stage
variable {X A J : Type} [PartialOrder X] [OrderBot X]
variable {a b c : Ordinal.{0}} {hc : ω₁ < c} {K : Key}
variable {P : Stage X A J a b hc K} {G : Set (Step X A J)}

theorem Meets.reading (h : P.Meets G) (j : J) {D : LadderTable}
    (same : SameLadders (P.label j) D) : PrefixReads D a b c hc K := by
  obtain ⟨f,inc,full⟩ := h.enumerated
  have occ (i : I) : f i ∈ unionNodes G := full ▸ mem_range_self i
  let F : Reading.Chain c.ToType := {
    node := fun i => P.node (f i)
    mono := P.monotone.comp inc.monotone
    count := fun i => P.count _ (occ i).1
    cover := by
      intro z
      obtain ⟨x,hx,hz⟩ := h.covers z
      rw [← full] at hx
      obtain ⟨i,rfl⟩ := hx
      exact ⟨i,hz⟩
    cont := h.continuous inc full }
  refine ⟨F,fun i => P.initial _ (occ i).1,?_,?_⟩
  · intro u v lt
    exact (P.pair j _ _ (occ u).1 (inc lt)).below
  intro δ hl
  obtain ⟨q,hq,hδ,t,ht,htq⟩ := h.tests _ (occ δ) j
  obtain ⟨i,hi,ti⟩ := h.continuous inc full δ hl (embedCut hc t)
    ((P.stamp_height (occ δ).1 t).mpr ht)
  have ladd : LadderAt D (otp (P.node (f δ)) ω₁) := by
    have t := P.ladders j _ (occ δ).1
    have e := same _ (P.initial _ (occ δ).1).1 (ladder_limit t)
    simpa only [LadderAt,e] using t
  refine ⟨ladd,P.target (f δ),P.present j _ (occ δ).1,i,hi,?_⟩
  intro k hk ik
  obtain ⟨ne,w,hw,kw⟩ := occ k
  obtain ⟨r,hr,u,v⟩ := h.directed q hq w hw
  have lt := (P.stamp_height (occ i).1 t).mp ti
  apply (transfer (hc := hc) same (P.count _ (occ δ).1) (P.pair j _ _ ne (inc hk)) _).mp
  exact (h.good _ hr).test _ (v.nodes kw) _ (u.nodes hδ) (inc hk) ne (j,t)
    (u.tests _ hδ htq) (lt.trans (P.inc (inc ik)))

end Successor.Stage

namespace Run

variable {X : Type} (U : Tree X)

def NodeFilter : Prop :=
  ∃ G : Set X, (∀ x ∈ G, ∀ y ∈ G, ∃ z, U.rel x z ∧ U.rel y z) ∧
    ∀ i, ∃ x ∈ G, i ≤ U.ht x

theorem branch (h : NodeFilter U) : Nonempty (Branch U) := by
  obtain ⟨G,link,cof⟩ := h
  have chain : Branches.Chain U G := by
    intro x y hx hy
    obtain ⟨z,u,v⟩ := link x hx y hy
    exact (le_total (U.ht x) (U.ht y)).imp (unique_below u v) (unique_below v u)
  have big : ¬G.Countable := by
    intro c
    obtain ⟨i,hi⟩ := bound (c.image U.ht)
    obtain ⟨x,hx,l⟩ := cof i
    exact l.not_gt (hi _ ⟨x,hx,rfl⟩)
  obtain ⟨B,_⟩ := chain_to_branch chain big
  exact ⟨B⟩

def ColorFilter : Prop :=
  ∃ G : Set (Finset (X × ℕ)), (∀ p ∈ G, ∀ q ∈ G, Wide.Compatible U univ p q) ∧
    ∀ x, ∃ p ∈ G, ∃ n, (x,n) ∈ p

theorem special (h : ColorFilter U) : Special U := by
  obtain ⟨G,hg,hc⟩ := h
  exact Wide.separates_of_cover G hg (fun x _ => hc x)

variable (T : Template) (r : Word)
def Block : Prop :=
  ∃ B : Branch T.tree, ∀ n,
    (∃ U : T.AlongTree B n (r n), NodeFilter U.tree) ∧
    (∃ V : T.AlongTree B n (!(r n)), ColorFilter V.tree)

theorem records (h : Block T r) : ∃ p, Tuple.tables.writes T.key p r := by
  obtain ⟨B,hb⟩ := h
  apply T.certified (B := B)
  intro n
  obtain ⟨⟨Y,hY⟩,⟨N,hN⟩⟩ := hb n
  exact ⟨⟨Y,branch _ hY⟩,⟨N,special _ hN⟩⟩


open Successor
variable (C : LadderTable)

/-- Witnesses from a quotient chain with one earlier ladder label. -/
def Seen : Prop :=
  ∃ i : Address,
    let a := i.1.toOrd.val
    let b := i.2.1.toOrd.val
    let c := i.2.2.toOrd.val
    ω₁ < a ∧ a < b ∧ b < c ∧ ∃ hc : ω₁ < c,
      ∃ (X A J : Type) (_ : PartialOrder X) (_ : OrderBot X)
        (P : Stage X A J a b hc T.key) (G : Set (Stage.Step X A J)),
          P.Meets G ∧ ∃ j, SameLadders (P.label j) C

theorem address (h : Seen T C) : ∃ i, AtAddress C i T.key := by
  obtain ⟨i,ha,hb,hc,h,X,A,J,o,b,P,G,g,j,same⟩ := h
  exact ⟨i,ha,hb,hc,h,g.reading j same⟩

/-- The schedules can use different stages since each reads the same key. -/
theorem psi (lad : ∀ C, GoodLadder C → Seen T C) (write : ∀ r, Block T r) : FixedPsi := by
  intro C good r
  obtain ⟨i,hi⟩ := address T C (lad C good)
  exact ⟨i,T.key,hi,records T r (write r)⟩

end Run
end Moore
