import PaperII.ACodeBase
import PaperII.WeakDiamond
import Neutral.PredU

/-! # Recovering an oscillation reading from the countable diagram

We present the collapsed union on natural-number labels. The even
columns record strict order. The odd columns record the distinguished
earlier nodes. The labels at 0, 1 and 2 name the three constants.
Repeated labels are harmless since order determines equality.
-/
namespace Neutral.BCode
open Moore Moore.Reading Moore.Reading.Check Neutral.ACode Ordinal Set
open scoped Classical
noncomputable section

variable {c e : O} {x : ℕ → c.ToType} {y : ℕ → e.ToType}

def Match (x : ℕ → c.ToType) (y : ℕ → e.ToType) : Prop :=
  ∀ i j, x i < x j ↔ y i < y j

def Lists (x : ℕ → c.ToType) (S : Set c.ToType) : Prop :=
  ∀ a ∈ S, ∃ i, x i = a

theorem Match.eq (r : Match x y) (i j : ℕ) : x i = x j ↔ y i = y j := by
  simp only [le_antisymm_iff, ← not_lt, r i j, r j i]

theorem Match.otp_eq (r : Match x y) {S : Set c.ToType} {T : Set e.ToType}
    (s : Lists x S) (t : Lists y T) (b : ∀ i, x i ∈ S ↔ y i ∈ T)
    {p q : O} (h : ∀ i, (x i).toOrd.val < p ↔ (y i).toOrd.val < q) :
    otp S p = otp T q := by
  choose k hk using fun a : ↥(proj S p) => s a.val a.property.1
  let f : ↥(proj S p) → ↥(proj T q) := fun a =>
    ⟨y (k a), (b _).mp ((hk a).symm ▸ a.property.1 : x (k a) ∈ S),
      (h _).mp (by rw [hk]; exact a.property.2)⟩
  have lt (a d : ↥(proj S p)) : f a < f d ↔ a < d := by
    change y (k a) < y (k d) ↔ a.val < d.val
    rw [← r, hk, hk]
  have inj : Function.Injective f := (show StrictMono f from fun a b => (lt a b).mpr).injective
  have onto : Function.Surjective f := by
    intro d
    obtain ⟨i,hi⟩ := t d.val d.property.1
    let a : ↥(proj S p) := ⟨x i,(b i).mpr (by rw [hi]; exact d.property.1),
      (h i).mpr (by rw [hi]; exact d.property.2)⟩
    exact ⟨a,Subtype.ext (((r.eq (k a) i).mp (hk a)).trans hi)⟩
  exact Ordinal.type_eq.mpr ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩, fun {a d} => lt a d⟩⟩

def Covers (x : ℕ → c.ToType) (S : Set c.ToType) : Prop :=
  Lists x S ∧ ∀ i, x i ∈ S

theorem Match.heights (r : Match x y) {S X : Set c.ToType} {T Y : Set e.ToType}
    (s : Covers x S) (t : Covers y T) (xs : X ⊆ S) (yt : Y ⊆ T)
    (b : ∀ i, x i ∈ X ↔ y i ∈ Y)
    {p q : O} (h : ∀ i, (x i).toOrd.val < p ↔ (y i).toOrd.val < q)
    (C : LadderTable) : imageHeights C X S p 0 = imageHeights C Y T q 0 := by
  have m (i : ℕ) : x i ∈ S ↔ y i ∈ T := iff_of_true (s.2 i) (t.2 i)
  have head := r.otp_eq s.1 t.1 m h
  have point (i) : otp S (x i).toOrd.val = otp T (y i).toOrd.val := by
    apply r.otp_eq s.1 t.1 m
    intro j
    exact (ToType.mk.symm.lt_iff_lt.trans (r j i)).trans ToType.mk.symm.lt_iff_lt.symm
  ext n
  change (0 ≤ n ∧ _) ↔ (0 ≤ n ∧ _)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,⟨u,v⟩,w⟩
    obtain ⟨i,rfl⟩ := s.1 a (xs u)
    rw [head,point] at w
    exact ⟨y i,⟨(b _).mp u,(h _).mp v⟩,w⟩
  · rintro ⟨a,⟨u,v⟩,w⟩
    obtain ⟨i,rfl⟩ := t.1 a (yt u)
    rw [← head,← point] at w
    exact ⟨x i,⟨(b _).mpr u,(h _).mpr v⟩,w⟩

variable {a b a' b' : O} {F : Chain c.ToType} {G : Chain e.ToType}
  {u v : Stream} {C : LadderTable} {z : Word} {δ : I}

structure Diagram (a b : O) {c : O} (F : Chain c.ToType) (z : Word) (δ : I)
    (ν : I) (j : ℕ → I) (x : ℕ → c.ToType) : Prop where
  lim : Limit ν
  high : δ < cut (F.node ν)
  below : ∀ n, j n < ν
  inc : StrictMono j
  cofinal : ∀ i < ν, ∃ n, i < j n
  covered : Covers x (F.node ν)
  mu : (x 0).toOrd.val = ω₁
  first : (x 1).toOrd.val = a
  second : (x 2).toOrd.val = b
  lt : ∀ i n, x i < x n ↔ z (Nat.pair i (n+n)) = true
  row : ∀ i n, x i ∈ F.node (j n) ↔ z (Nat.pair i (n+n+1)) = true

variable {ν ξ : I} {j l : ℕ → I}

theorem Diagram.tail (d : Diagram a b F z δ ν j x) (r : Reads C a b c F u) (k : ℕ) :
    AtLimit (cut (F.node ν)) ∧ ∃ N : ℕ, ∀ n ≥ N,
      k < height (C (otp (F.node ν) ω₁)) (otp (F.node (j n)) ω₁) ∧
      Pass C a b (F.node (j n)) (F.node ν) (u (cut (F.node ν))) := by
  obtain ⟨hl,t,ht,h⟩ := r.test ν d.lim
  refine ⟨by rw [AtLimit,cut_val (r.init ν)]; exact ladder_limit hl,?_⟩
  have hc := r.cuts.1.trans (r.cuts.2.1.trans r.cuts.2.2)
  obtain ⟨i,hi,mem⟩ := F.cont ν d.lim _ ((ladder_mem (a := a) (b := b) (hc := hc)
    (r.init ν) (r.init ν) hl k).mpr (hl.2.1 k))
  obtain ⟨N,hN⟩ := d.cofinal (max t i) (max_lt ht hi)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨tn,in'⟩ := max_lt_iff.mp (hN.trans_le (d.inc.monotone hn))
  exact ⟨(lt_height_iff hl.1.monotone (hl.2.2 _ (r.inc (d.below n))) k).mpr
    ((ladder_mem (r.init (j n)) (r.init ν) hl k).mp (F.mono in'.le mem)),
      h (j n) (d.below n) tn⟩

theorem Diagram.agree (d : Diagram a b F z δ ν j x) (w : Diagram a' b' G z δ ξ l y)
    (r : Reads C a b c F u) (s : Reads C a' b' e G v) :
    cut (F.node ν) = cut (G.node ξ) ∧ u (cut (F.node ν)) = v (cut (G.node ξ)) := by
  have t : Match x y := fun i n => (d.lt i n).trans (w.lt i n).symm
  have cmp (m i : ℕ) : (x i).toOrd.val < (x m).toOrd.val ↔
      (y i).toOrd.val < (y m).toOrd.val :=
    (ToType.mk.symm.lt_iff_lt.trans (t i m)).trans ToType.mk.symm.lt_iff_lt.symm
  have mu (i) : (x i).toOrd.val < ω₁ ↔ (y i).toOrd.val < ω₁ := by
    simpa only [d.mu,w.mu] using cmp 0 i
  have co := t.otp_eq d.covered.1 w.covered.1
    (fun i => iff_of_true (d.covered.2 i) (w.covered.2 i)) mu
  refine ⟨congrArg index co,?_⟩
  funext k
  obtain ⟨_,m,hm⟩ := d.tail r k
  obtain ⟨_,n,hn⟩ := w.tail s k
  let p := max m n
  obtain ⟨h,hp⟩ := hm p (le_max_left m n)
  obtain ⟨_,hq⟩ := hn p (le_max_right m n)
  have same (i) : x i ∈ F.node (j p) ↔ y i ∈ G.node (l p) :=
    (d.row i p).trans (w.row i p).symm
  have eq {p₁ p₂ : O} := t.heights (p := p₁) (q := p₂) d.covered w.covered (F.mono (d.below p).le)
    (G.mono (w.below p).le) same (C := C)
  have one := eq (p₁ := a) (p₂ := a') (fun i => by simpa only [d.first,w.first] using cmp 1 i)
  have two := eq (p₁ := b) (p₂ := b') (fun i => by simpa only [d.second,w.second] using cmp 2 i)
  have three := eq (p₁ := c) (p₂ := e) (fun i =>
    iff_of_true (x i).toOrd.property (y i).toOrd.property)
  have low := t.otp_eq (fun o ho => d.covered.1 o (F.mono (d.below p).le ho))
    (fun o ho => w.covered.1 o (G.mono (w.below p).le ho)) same mu
  obtain ⟨_,first⟩ := hp k h
  rw [one,two,three] at first
  rw [co,low] at h
  exact first.unique (hq k h).choose_spec

def Responds (C : LadderTable) (a b : O) {c : O} (F : Chain c.ToType) (f : Writer) : Prop :=
  ∀ δ : I, AtLimit δ → ∃ z, Writes (f ∘ Pred.ladder_seq C δ) z ∧
    ∃ ν j x, Diagram a b F z δ ν j x

def Principle : Prop :=
  ∀ C, GoodLadder C → ∀ (a b c : O), c < ω_ 2 → ∀ F : Chain c.ToType,
    Good a b c F → ∃ f, Responds C a b F f

def Represents (C : LadderTable) (g : Key) (f : Writer) : Prop :=
  ∃ (i : Address) (F : Chain i.2.2.toOrd.val.ToType) (u : Stream),
    ACode.Reads C i.1.toOrd.val i.2.1.toOrd.val i.2.2.toOrd.val F u ∧
    (∀ d, AtLimit d → ALM.presents (u d) g d) ∧
    Responds C i.1.toOrd.val i.2.1.toOrd.val F f

theorem predict (hC : GoodLadder C) (g h : Key) (f k : Writer)
    (a : Represents C g f) (b : Represents C h k) (δ : I) (hδ : AtLimit δ)
    (hist : ∀ i < δ, f i = k i) : δ ∈ g ↔ δ ∈ h := by
  obtain ⟨_,_,_,r,p,w⟩ := a
  obtain ⟨_,_,_,s,q,t⟩ := b
  obtain ⟨z,hz,ν,j,x,d⟩ := w δ hδ
  obtain ⟨z',hz',ξ,l,y,e⟩ := t δ hδ
  have same : f ∘ Pred.ladder_seq C δ = k ∘ Pred.ladder_seq C δ := by
    funext n
    apply hist
    apply ToType.mk.symm.lt_iff_lt.mp
    exact (Pred.ladderSeq_ok hC hδ n).trans_lt ((hC _ δ.toOrd.property hδ).2.1 n)
  rw [same] at hz
  have zz := writes_unique hz hz'
  subst z'
  obtain ⟨he,hw⟩ := d.agree e r s
  have hp := p _ (d.tail r 0).1
  rw [hw,he] at hp
  exact ALM.decode hp (q _ (e.tail s 0).1) e.high

theorem joint
    (a : ∀ C, GoodLadder C → ∀ g : Key, ∃ i f,
      ACode.codes C i f ∧ ∀ δ, AtLimit δ → ALM.presents (f δ) g δ)
    (b : Principle) : Cardinal.continuum.{0} = 2 ^ Cardinal.aleph 1 := by
  obtain ⟨C,hC⟩ := ladder_exists
  refine PaperII.WeakDiamond.writer (Represents C) ?_ (predict hC)
  intro g
  obtain ⟨i,u,⟨F,r⟩,p⟩ := a C hC g
  obtain ⟨f,hf⟩ := b C hC _ _ _ i.2.2.toOrd.property F r.toGood
  exact ⟨f,i,F,u,r,p,hf⟩

end
end Neutral.BCode
