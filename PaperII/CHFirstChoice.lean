import PaperII.CHFirstFiber

/-! # Coherent ground rows for the existential stream

At a limit row take exactly the freely chosen presentation attached
to the row. Outside the limit-height range, a countable decision of
the prefix key suffices. Compatibility at a designated height follows
from strict growth, not a uniform choice of coding real in advance.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open Moore.PsiBool (Choice Local)
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}

structure RowCode (d : I) where
  word : Word
  key : Key
  sets : ℕ → ALM.V
  trans : ALM.transitive word sets
  marks : ∀ x, ALM.graph key d x ↔ ∃ i, word (2*i+1) = true ∧ sets i = x

def RowCode.item {d : I} (r : RowCode d) (i : ℕ) : Syntax.H :=
  ⟨_,ACode.enumeration_small r.trans i⟩

theorem RowCode.full {d : I} (r : RowCode d) : ACode.Full r.key r.word d
    (fun i x => r.item i = x) :=
  ACode.full_of_graph r.trans r.marks (fun _ _ => Subtype.ext_iff)

theorem Input.Fixed.unique {p : P} {d : O} {C B : LadderTable}
    (h : D.Fixed p d C) (z : D.Fixed p d B) : C d = B d := by
  funext n
  have l (x) := (h.2 n x).atP.symm.trans (z.2 n x).atP
  exact le_antisymm (le_of_not_gt (fun t => lt_irrefl _ ((l _).mpr t)))
    (le_of_not_gt (fun t => lt_irrefl _ ((l _).mp t)))

namespace Fiber
variable {u v : Fiber e} {i j d : I} {r w : Row c}

theorem Pick.cut_lt (h : u.Pick i r) (k : u.Pick j w) (l : i < j) :
    ACode.cut r.node < ACode.cut w.node :=
  ToType.mk.symm.lt_iff_lt.mp ((ACode.cut_val h.node.initial).trans_lt
    ((h.ahead k l).height.trans_eq (ACode.cut_val k.node.initial).symm))

theorem Pick.cut_eq (h : u.Pick i r) (k : u.Pick j w)
    (l : ACode.cut r.node = ACode.cut w.node) : r = w := by
  rcases lt_trichotomy i j with t | rfl | t
  · exact ((h.cut_lt k t).ne l).elim
  · exact h.same k
  exact ((k.cut_lt h t).ne l.symm).elim

theorem Pick.refine (h : u.Pick i r) (lim : Limit i) :
    ∃ v ≤ u, ∃ s : Stem a b c, v.History s ∧ i ≤ s.top ∧ s.rows i = r ∧
      D.Done a b i s.rows v.base := by
  obtain ⟨s,m,k,t⟩ := h
  obtain ⟨q,l,d⟩ := ((D.task K).active_at ..).mp m.active i k lim u.base le_rfl
  exact ⟨u.shift q,shift_le l,s,m.down (shift_le l),k,t,d⟩

def Coherent (d : I) (u : Fiber e) (z : RowCode d) : Prop :=
  D.Knows u.base d z.key ∧
  ∀ v ≤ u, ∀ j r, v.Pick j r → Limit j → ACode.cut r.node = d → z.word = r.word

theorem Coherent.down {z : RowCode d} (h : u.Coherent d z) (l : v ≤ u) : v.Coherent d z :=
  ⟨h.1.down (base_le l),fun _ m => h.2 _ (m.trans l)⟩

theorem coherent_dense (t : Total P) (d : I) (u : Fiber e) :
    ∃ v ≤ u, ∃ z, v.Coherent d z := by
  by_cases h : ∃ v ≤ u, ∃ i r, v.Pick i r ∧ Limit i ∧ ACode.cut r.node = d
  · obtain ⟨v,l,i,r,h,lim,rfl⟩ := h
    obtain ⟨w,k,s,_,_,eq,C,g,_,hg,hc,_⟩ := h.refine lim
    rw [eq] at hg hc
    obtain ⟨f,hf,hm⟩ := hc
    refine ⟨w,k.trans l,⟨r.word,g,f,hf,hm⟩,hg,?_⟩
    intro x m j y g _ p
    exact congrArg Row.word (g.cut_eq (h.down (m.trans k)) p).symm
  obtain ⟨q,l,g,known⟩ := D.decide_key t u.base d
  obtain ⟨r,f,hf,hm⟩ := code_exists g d
  refine ⟨u.shift q,shift_le l,⟨r,g,f,hf,hm⟩,known,?_⟩
  intro w m j y k lim p
  exact (h ⟨w,m.trans (shift_le l),j,y,k,lim,p⟩).elim

theorem code_choice (t : Total P) (d : I) (e : Mix.Coding (D.task K).system E) :
    ∃ B : Choice (Fiber e) (RowCode d), ∀ u z, B.pick u z → u.Coherent d z :=
  Choice.choose _ (coherent_dense t d) (fun _ _ _ l h => h.down l)

def codes (t : Total P) (e : Mix.Coding (D.task K).system E) (d : I) :=
  (code_choice t d e).choose

theorem coherent (t : Total P) {z : RowCode d} (h : (codes t e d).pick u z) : u.Coherent d z :=
  (code_choice t d e).choose_spec _ _ h


abbrev Scanner := ℕ → ℕ → ℕ

def Checked (C : LadderTable) (a b : O) (x y : Row c) (f : Scanner) : Prop :=
  ∀ k < height (C (otp y.node ω₁)) (otp x.node ω₁),
    ACode.RevBit (imageHeights C x.node y.node a 0) (imageHeights C x.node y.node b 0)
      (imageHeights C x.node y.node c 0) k (y.word k) (f k)

theorem checked {C : LadderTable} (h : ACode.Pass C a b r.node w.node w.word) :
    ∃ f, Checked C a b r w f := by
  let G (k : ℕ) := ACode.RevBit (imageHeights C r.node w.node a 0)
    (imageHeights C r.node w.node b 0) (imageHeights C r.node w.node c 0) k (w.word k)
  have ex (k : ℕ) : ∃ f, k < height (C (otp w.node ω₁)) (otp r.node ω₁) → G k f := by
    by_cases l : k < height (C (otp w.node ω₁)) (otp r.node ω₁)
    · obtain ⟨f,t⟩ := h k l
      exact ⟨f,fun _ => t⟩
    exact ⟨fun _ => 0,fun t => (l t).elim⟩
  choose f g using ex
  exact ⟨f,g⟩

theorem Checked.change {C B : LadderTable} {f : Scanner} {p : P}
    (z : Checked C a b r w f) (x : D.Locked p a b w.node C)
    (y : D.Locked p a b w.node B) : Checked B a b r w f := by
  unfold Checked imageHeights at z ⊢
  rw [x.1.unique y.1,x.2.1.unique y.2.1,x.2.2.1.unique y.2.2.1,x.2.2.2.unique y.2.2.2] at z
  exact z

def Works (δ j : I) (u : Fiber e) (f : Scanner) : Prop :=
  ∀ v ≤ u, ∀ x y, v.Pick j x → v.Pick δ y → ∀ C,
    D.Locked v.base a b y.node C → ACode.Pass C a b x.node y.node y.word → Checked C a b x y f

theorem works_dense (δ j : I) (u : Fiber e) : ∃ v ≤ u, ∃ f, v.Works δ j f := by
  by_cases h : ∃ v ≤ u, ∃ x y, v.Pick j x ∧ v.Pick δ y ∧ ∃ C,
      D.Locked v.base a b y.node C ∧ ACode.Pass C a b x.node y.node y.word
  · obtain ⟨v,k,x,y,hx,hy,C,t,p⟩ := h
    obtain ⟨f,hf⟩ := checked (r := x) (w := y) p
    refine ⟨v,k,f,?_⟩
    intro w l r s hr hs B z _
    cases hr.same (hx.down l)
    cases hs.same (hy.down l)
    exact hf.change (t.down (base_le l)) z
  exact ⟨u,le_rfl,fun _ _ => 0,fun v k r w l m C t hp => (h ⟨v,k,r,w,l,m,C,t,hp⟩).elim⟩

theorem scan_choice (e : Mix.Coding (D.task K).system E) (δ j : I) :
    ∃ B : Choice (Fiber e) Scanner, ∀ u z, B.pick u z → u.Works δ j z :=
  Choice.choose _ (works_dense δ j) (fun _ _ _ l h v k => h v (k.trans l))

def scans (e : Mix.Coding (D.task K).system E) (δ j : I) := (scan_choice e δ j).choose

theorem works {δ j : I} {z : Scanner} (h : (scans e δ j).pick u z) : u.Works δ j z :=
  (scan_choice e δ j).choose_spec _ _ h

end Fiber
end
end PaperII.CHFirst
