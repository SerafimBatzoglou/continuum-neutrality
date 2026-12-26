import Neutral.ALM
import Neutral.DirectSyntax

/-! # The reversed oscillation reading of ALM

Numbering the occupied gaps strictly to the *right* of a given gap gives
its bit position in the reversed word. No cutoff is applied to the three
height images. The requested prefix length still comes from the μ-cut.
-/
namespace Neutral.ACode
open Moore Moore.Reading Moore.Reading.Check Ordinal Set
open scoped Classical
noncomputable section

def Numbered (x y z : Set ℕ) (s k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < k, s < f i ∧ Scan.Occupied x y z (f i)) ∧
  (∀ i < k, ∀ j < k, f i = f j → i = j) ∧
  ∀ p > s, Scan.Occupied x y z p → ∃ i < k, f i = p

def RevBit (x y z : Set ℕ) (k : ℕ) (b : Bool) (f : ℕ → ℕ) : Prop :=
  ∃ s p q, (s = 0 ∨ s - 1 ∈ x) ∧ First x y s p ∧ First x z s q ∧
    Numbered x y z s k f ∧ (q < p ↔ b = true)

variable {x y z : Set ℕ} {s t k : ℕ} {f g : ℕ → ℕ}

theorem Numbered.mem (h : Numbered x y z s k f) (p : ℕ) :
    p ∈ (Finset.range k).image f ↔ s < p ∧ Scan.Occupied x y z p := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact h.1 i (Finset.mem_range.mp hi)
  · rintro ⟨hp,ho⟩
    obtain ⟨i,hi,rfl⟩ := h.2.2 p hp ho
    exact ⟨i,Finset.mem_range.mpr hi,rfl⟩

theorem Numbered.card (h : Numbered x y z s k f) : ((Finset.range k).image f).card = k := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  exact fun i hi j hj => h.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)

theorem Numbered.not_lt (h : Numbered x y z s k f) (u : Numbered x y z t k g)
    (ht : Scan.Occupied x y z t) : ¬s < t := by
  intro hst
  have sub : (Finset.range k).image g ⊆ (Finset.range k).image f := by
    intro p hp
    obtain ⟨htp,ho⟩ := (u.mem p).mp hp
    exact (h.mem p).mpr ⟨hst.trans htp,ho⟩
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨t,(h.mem t).mpr ⟨hst,ht⟩,fun hh => (lt_irrefl t) ((u.mem t).mp hh).1⟩)
  rw [u.card,h.card] at lt
  exact lt_irrefl _ lt

theorem RevBit.unique {b d : Bool} (h : RevBit x y z k b f) (u : RevBit x y z k d g) :
    b = d := by
  obtain ⟨s,p,q,hs,hp,hq,hf,hb⟩ := h
  obtain ⟨t,r,v,ht,hr,hv,hg,hd⟩ := u
  have os : Scan.Occupied x y z s := ⟨hs,⟨p,hp.1⟩,⟨q,hq.1⟩⟩
  have ot : Scan.Occupied x y z t := ⟨ht,⟨r,hr.1⟩,⟨v,hv.1⟩⟩
  have st := le_antisymm (le_of_not_gt (hg.not_lt hf os)) (le_of_not_gt (hf.not_lt hg ot))
  subst t
  have pr := ((Nat.find_eq_iff os.2.1).mpr hp).symm.trans ((Nat.find_eq_iff os.2.1).mpr hr)
  have qv := ((Nat.find_eq_iff os.2.2).mpr hq).symm.trans ((Nat.find_eq_iff os.2.2).mpr hv)
  subst r v
  exact Bool.eq_iff_iff.mpr (hb.symm.trans hd)

variable {a b c : O} {C : LadderTable}

/-- The no-last condition and a strict bound in each later projection. -/
def Progress (node : I → Set c.ToType) (p : O) : Prop :=
  (∀ i x, x ∈ proj (node i) p → ∃ y ∈ proj (node i) p, x < y) ∧
  ∀ i j : I, i < j → ∃ y ∈ proj (node j) p, ∀ x ∈ proj (node i) p, x < y

def Contains (node : I → Set c.ToType) (p : O) : Prop :=
  ∀ i, ∃ x ∈ node i, x.toOrd.val = p

def Extra (a b : O) (node : I → Set c.ToType) : Prop :=
  Contains node ω₁ ∧ Contains node a ∧ Contains node b ∧
  Progress node ω₁ ∧ Progress node a ∧ Progress node b ∧ Progress node c

structure Good (a b c : O) (F : Chain c.ToType) : Prop where
  cuts : ω₁ < a ∧ a < b ∧ b < c
  init : ∀ i, InitialMu (F.node i)
  inc : StrictMono (fun i => otp (F.node i) ω₁)
  extra : Extra a b F.node

def Pass (C : LadderTable) (a b : O) (X Y : Set c.ToType) (r : Word) : Prop :=
  ∀ k < height (C (otp Y ω₁)) (otp X ω₁), ∃ f,
    RevBit (imageHeights C X Y a 0) (imageHeights C X Y b 0)
      (imageHeights C X Y c 0) k (r k) f

def cut (Y : Set c.ToType) : I := index (otp Y ω₁)

structure Reads (C : LadderTable) (a b c : O) (F : Chain c.ToType) (u : Stream) : Prop
    extends Good a b c F where
  test : ∀ δ, Limit δ → LadderAt C (otp (F.node δ) ω₁) ∧
    ∃ t < δ, ∀ j < δ, t < j → Pass C a b (F.node j) (F.node δ) (u (cut (F.node δ)))

def codes (C : LadderTable) (i : Address) (u : Stream) : Prop :=
  ∃ F, Reads C i.1.toOrd.val i.2.1.toOrd.val i.2.2.toOrd.val F u

theorem ladder_limit {d : O} (h : LadderAt C d) : Order.IsSuccLimit d := by
  refine ⟨fun hmin => (h.2.1 0).not_ge (hmin (h.2.1 0).le),Order.isSuccPrelimit_of_succ_lt ?_⟩
  intro r hr
  obtain ⟨i,hi⟩ := h.2.2 r hr
  exact (Order.succ_le_of_lt (hi.trans_lt (h.1 (Nat.lt_succ_self i)))).trans_lt (h.2.1 _)

theorem cut_val {Y : Set c.ToType} (h : InitialMu Y) : (cut Y).toOrd.val = otp Y ω₁ :=
  index_val h.1

theorem Pass.unique {X Y : Set c.ToType} {u v : Word} (h : Pass C a b X Y u)
    (e : Pass C a b X Y v) (hk : k < height (C (otp Y ω₁)) (otp X ω₁)) :
    u k = v k := by
  obtain ⟨_,hu⟩ := h k hk
  obtain ⟨_,hv⟩ := e k hk
  exact hu.unique hv

theorem Reads.agree {F G : Chain c.ToType} {u v : Stream}
    (h : Reads C a b c F u) (e : Reads C a b c G v) (i : I) :
    ∃ d > i, AtLimit d ∧ u d = v d := by
  have hc := h.cuts.1.trans (h.cuts.2.1.trans h.cuts.2.2)
  obtain ⟨r,hr⟩ := F.cover (embedCut hc i)
  obtain ⟨δ,hrδ,hl,heq,hm⟩ := F.common_limit G r
  obtain ⟨hlad,t,ht,hU⟩ := h.test δ hl
  obtain ⟨_,s,hs,hV⟩ := e.test δ hl
  rw [← heq] at hV
  refine ⟨cut (F.node δ),?_,?_,?_⟩
  · have ie : (embedCut hc i).toOrd.val = i.toOrd.val := by simp [embedCut,ToType.toOrd]
    apply ToType.mk.symm.lt_iff_lt.mp
    exact ie.symm.trans_lt ((((h.init δ).2 _ (ie.trans_lt i.toOrd.property)).mp
      (F.mono hrδ.le hr)).trans_eq (cut_val (h.init δ)).symm)
  · rw [AtLimit,cut_val (h.init δ)]
    exact ladder_limit hlad
  funext k
  have hk := (ladder_mem (a := a) (b := b) (hc := hc) (h.init δ)
    (h.init δ) hlad k).mpr (hlad.2.1 k)
  obtain ⟨r,hr,hrk⟩ := F.cont _ hl _ hk
  obtain ⟨j,hj,hmax,hfg⟩ := hm (max t (max s r)) (max_lt ht (max_lt hs hr))
  obtain ⟨htj,hsrj⟩ := max_lt_iff.mp hmax
  obtain ⟨hsj,hrj⟩ := max_lt_iff.mp hsrj
  have hv := hV j hj hsj
  rw [← hfg] at hv
  exact (hU j hj htj).unique hv
    ((lt_height_iff hlad.1.monotone (hlad.2.2 _ (h.inc hj)) k).mpr
      ((ladder_mem (h.init j) (h.init δ) hlad k).mp (F.mono hrj.le hrk)))

theorem agreement : ∀ C, GoodLadder C → ∀ i f h, codes C i f → codes C i h →
    ∀ k, ∃ δ > k, AtLimit δ ∧ f δ = h δ := by
  rintro C _ i f h ⟨F,p⟩ ⟨G,q⟩
  exact p.agree q

end
end Neutral.ACode
