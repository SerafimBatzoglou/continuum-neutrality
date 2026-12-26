import PaperII.ACode
import Neutral.ATest
import Neutral.Flatten
import Neutral.Shape

/-! # Countable approximations for the first CH order

Each row contains a countable node and a freely chosen real. The real is
tested only at limit indices. To avoid thinning the final filtration we
enforce the four growth conditions already at every pair of indices.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Compact Ordinal Cardinal Set
open scoped Classical
noncomputable section

variable {a b c p : O} {X Y : Set c.ToType}

structure Cuts (a b c : O) : Prop extends Game.Cuts a b c where
  low : ω₁ < a
  ab : a < b
  bc : b < c

theorem stage_cuts {θ : Long.K} {M : Long.K → Prop} (s : Long.Source θ M)
    (u : Long.Triple θ M) : Cuts u.a.ord u.b.ord u.c.ord := by
  have ma := s.large _ u.ma
  have mb := s.large _ u.mb
  have mc := s.large _ u.mc
  have hi := (Moore.Iteration.Ground.Prepared.of_inaccessible ma).large
  have ha := (ord_aleph 1).symm.trans_lt (ord_lt_ord.mpr hi)
  have ab := ord_lt_ord.mpr u.ab
  have bc := ord_lt_ord.mpr u.bc
  refine ⟨⟨ha.trans (ab.trans bc),(ab.trans bc).le,bc.le,?_,?_,?_⟩,ha,ab,bc⟩
  · exact hi.trans_eq ((cof_toType _).trans ma.isRegular.cof_ord).symm
  · exact ((mk_ord_toType _).trans_lt u.ab).trans_eq
      ((cof_toType _).trans mb.isRegular.cof_ord).symm
  · exact ((mk_ord_toType _).trans_lt u.bc).trans_eq
      ((cof_toType _).trans mc.isRegular.cof_ord).symm

def OpenCut (X : Set c.ToType) (p : O) : Prop :=
  ∀ x ∈ proj X p, ∃ y ∈ proj X p, x < y

def HasPoint (X : Set c.ToType) (p : O) : Prop := ∃ x ∈ X, x.toOrd.val = p

structure Node (a b : O) (X : Set c.ToType) : Prop extends Shape X where
  mu : HasPoint X ω₁
  first : HasPoint X a
  second : HasPoint X b
  openMu : OpenCut X ω₁
  openA : OpenCut X a
  openB : OpenCut X b
  openC : OpenCut X c

theorem bound_mu (K : Cuts a b c) (h : Shape X) (k : Shape Y) (e : Ahead a b X Y) :
    CutBound X Y ω₁ := by
  let i : I := ToType.mk ⟨otp X ω₁,h.initial.1⟩
  have v : (up K.mu.le i).toOrd.val = otp X ω₁ :=
    (up_val K.mu.le i).trans (by simp [i,ToType.toOrd])
  have u := v.trans_lt h.initial.1
  exact ⟨_,⟨(k.initial.2 _ u).mpr (v.trans_lt e.height),u⟩,fun x hx =>
    ((h.initial.2 _ hx.2).mp hx.1).trans_eq v.symm⟩

theorem open_limit {F : ℕ → Set c.ToType}
    (e : ∀ n, CutBound (F n) (F (n+1)) p) : OpenCut (⋃ i, F i) p := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
  obtain ⟨y,hy,l⟩ := e n
  exact ⟨y,⟨mem_iUnion.mpr ⟨n+1,hy.1⟩,hy.2⟩,
    ToType.mk.symm.lt_iff_lt.mp (l x ⟨hn,hx.2⟩)⟩

theorem grow (K : Cuts a b c) (h : Shape X) (s : Y.Countable) :
    ∃ Z, Node a b Z ∧ Y ⊆ Z ∧ Ahead a b X Z := by
  let u : c.ToType := ToType.mk ⟨ω₁,K.mu⟩
  let v : c.ToType := ToType.mk ⟨a,K.ab.trans K.bc⟩
  let w : c.ToType := ToType.mk ⟨b,K.bc⟩
  obtain ⟨Z,z,e,k⟩ := extend_shape K.toCuts h (((s.insert u).insert v).insert w)
  simp only [insert_subset_iff] at e
  have step (T : {U : Set c.ToType // Shape U}) :
      ∃ W : {U : Set c.ToType // Shape U}, Ahead a b T.val W.val := by
    obtain ⟨U,g,_,d⟩ := extend_shape K.toCuts T.property countable_empty
    exact ⟨⟨U,g⟩,d⟩
  choose next' rise using step
  let T (n : ℕ) := next'^[n] (⟨Z,z⟩ : {U : Set c.ToType // Shape U})
  let F (n : ℕ) := (T n).val
  have inc (n) : Ahead a b (F n) (F (n+1)) := by
    have a : T (n+1) = next' (T n) := Function.iterate_succ_apply' ..
    unfold F
    rw [a]
    exact rise _
  have sub : Z ⊆ ⋃ n, F n := subset_iUnion F 0
  have small : (⋃ n, F n).Countable := countable_iUnion fun n => (T n).property.small
  have ini : InitialMu (⋃ n, F n) := by
    apply initial_of_down K.mu.le small
    intro i j hi hji
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi
    have hh : InitialMu (F n) := (T n).property.initial
    refine mem_iUnion.mpr ⟨n,(hh.2 _ ((up_val K.mu.le j).trans_lt j.toOrd.property)).mpr ?_⟩
    exact (show (up K.mu.le j).toOrd.val < (up K.mu.le i).toOrd.val from
      ToType.mk.symm.strictMono (up_mono K.mu.le hji)).trans
      ((hh.2 _ ((up_val K.mu.le i).trans_lt i.toOrd.property)).mp hn)
  refine ⟨_,⟨⟨small,ini⟩,⟨u,sub e.2.2.1,by simp [u,ToType.toOrd]⟩,
    ⟨v,sub e.2.1,by simp [v,ToType.toOrd]⟩,⟨w,sub e.1,by simp [w,ToType.toOrd]⟩,
    open_limit (fun n => bound_mu K (T n).property (T (n+1)).property (inc n)),
    open_limit (fun n => (inc n).first), open_limit (fun n => (inc n).second),
    open_limit (fun n => (inc n).third)⟩,e.2.2.2.trans sub,k.widen sub⟩

/-- Rows are enumerated on ℕ. The enumeration gives a collapse map without
requiring any choice of names for a final enumeration. -/
structure Row (c : O) where
  list : ℕ → c.ToType
  word : Word

def Row.node (r : Row c) := range r.list

theorem Node.row (h : Node a b X) (r : Word) :
    ∃ t : Row c, t.node = X ∧ t.word = r := by
  obtain ⟨x,hx,_⟩ := h.mu
  obtain ⟨e,s⟩ := h.small.exists_eq_range ⟨x,hx⟩
  exact ⟨⟨e,r⟩,s.symm,rfl⟩

structure Stem (a b c : O) where
  top : I
  rows : I → Row c
  good : ∀ i ≤ top, Node a b (rows i).node
  strict : ∀ j ≤ top, ∀ i < j, Ahead a b (rows i).node (rows j).node
  cont : ∀ δ ≤ top, Limit δ → ∀ x ∈ (rows δ).node, ∃ i < δ, x ∈ (rows i).node

namespace Stem

instance : Preorder (Stem a b c) where
  le p q := q.top ≤ p.top ∧ ∀ i ≤ q.top, p.rows i = q.rows i
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ u v := ⟨v.1.trans u.1,fun i h => (u.2 i (h.trans v.1)).trans (v.2 i h)⟩

variable (s : Stem a b c)

def node (i : I) := (s.rows i).node

theorem sub {i j} (l : i ≤ j) (u : j ≤ s.top) : s.node i ⊆ s.node j := by
  obtain rfl|g := eq_or_lt_of_le l
  · exact Subset.refl _
  exact (s.strict j u i g).sub

theorem start (K : Cuts a b c) (h : X.Countable) :
    ∃ t : Stem a b c, X ⊆ t.node t.top ∧ ∀ δ ≤ t.top, ¬Limit δ := by
  obtain ⟨Y,y,_⟩ := thicken K.mu.le countable_empty
  obtain ⟨Z,z,g,_⟩ := grow K y h
  obtain ⟨r,l,_⟩ := z.row (fun _ => false)
  obtain ⟨i,_,min⟩ := wellFounded_lt.has_min (univ : Set I) (by
    exact ⟨ToType.mk ⟨0,omega_pos 1⟩,trivial⟩)
  have no (j) (u : j ≤ i) (k) (v : k < j) : False := min k trivial (v.trans_le u)
  have lim (δ) (u : δ ≤ i) (v : Limit δ) : False :=
    v.1.elim (no δ u)
  exact ⟨⟨i,fun _ => r,fun _ _ => l.symm ▸ z,
    fun j u k v => (no j u k v).elim,fun δ u v => (lim δ u v).elim⟩,
    show X ⊆ r.node from l.symm ▸ g,lim⟩

theorem append (K : Cuts a b c) (h : X.Countable) :
    ∃ t ≤ s, s.top < t.top ∧ X ⊆ t.node t.top ∧
      (∀ δ ≤ t.top, Limit δ → δ ≤ s.top) ∧ (∀ i, s.top < i → t.top ≤ i) := by
  let : NoMaxOrder I := ⟨fun i => ⟨_,ListStep.Tower.next_high i⟩⟩
  obtain ⟨Y,y,xy,g⟩ := grow K (s.good _ le_rfl).toShape h
  obtain ⟨r,er,_⟩ := y.row (fun _ => false)
  let F (i : I) := if i ≤ s.top then s.rows i else r
  have old (i) (l : i ≤ s.top) : F i = s.rows i := ite_eq_left l
  have fresh (i) (l : s.top < i) : (F i).node = Y := by simp [F,l.not_ge,er]
  have lim (δ) (u : δ ≤ Order.succ s.top) (v : Limit δ) : δ ≤ s.top := by
    by_contra! k
    obtain ⟨_,l,m⟩ := v.2 _ k
    exact (Order.succ_le_of_lt l).not_gt (m.trans_le u)
  refine ⟨⟨Order.succ s.top,F,?_,?_,?_⟩,⟨(Order.lt_succ s.top).le,old⟩,Order.lt_succ _,
    show X ⊆ (F (Order.succ s.top)).node from (fresh _ (Order.lt_succ _)).symm ▸ xy,lim,fun _ l => Order.succ_le_of_lt l⟩
  · intro i _
    rcases le_or_gt i s.top with l|l
    · rw [old i l]
      exact s.good i l
    rw [fresh i l]
    exact y
  · intro j hj i hi
    have u := Order.lt_succ_iff.mp (hi.trans_le hj)
    rw [old _ u]
    rcases le_or_gt j s.top with l|l
    · rw [old j l]
      exact s.strict j l i hi
    rw [fresh j l]
    exact g.shrink (s.sub u le_rfl)
  intro δ h l x hx
  have p := lim δ h l
  rw [old δ p] at hx
  obtain ⟨i,b,m⟩ := s.cont δ p l x hx
  exact ⟨i,b,by rw [old i (b.le.trans p)]; exact m⟩

end Stem
end
end PaperII.CHFirst
