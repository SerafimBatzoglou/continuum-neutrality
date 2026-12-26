import Moore.Readout

/-!
A ladder name may be undecided at infinitely many arguments. Only a
finite initial segment of each of four rows is needed to settle a
particular oscillation test. The guessed continuation has no role.
-/
namespace Moore.Reading
open Ordinal Set
noncomputable section
universe u
abbrev Mark := Ordinal.{0} → ℕ → Ordinal.{0} → Prop
namespace Mark
open scoped Classical

def guess (d : Mark) : LadderTable :=
  fun δ n => if h : ∃ ξ, d δ n ξ then h.choose else 0

def Locked (d : Mark) (δ γ : Ordinal.{0}) : Prop :=
  ∃ k : ℕ, γ ≤ guess d δ k ∧ ∀ j ≤ k, ∃ ξ, d δ j ξ

def Agrees (d : Mark) (C : LadderTable) (δ : Ordinal.{0}) : Prop :=
  ∀ j ξ, d δ j ξ → C δ j = ξ

theorem guess_eq {d : Mark} {C : LadderTable} {δ : Ordinal.{0}} (h : Agrees d C δ)
    {j : ℕ} (e : ∃ ξ, d δ j ξ) : C δ j = guess d δ j := by
  simp [guess,e,h j _ e.choose_spec]

theorem rigid {d : Mark} {C : LadderTable} {δ γ β : Ordinal.{0}}
    (fixed : Locked d δ γ) (h : Agrees d C δ) (le : β ≤ γ) :
    height (C δ) β = height (guess d δ) β := by
  obtain ⟨k,hk,hk'⟩ := fixed
  have same (n) (hn : n ≤ k) := guess_eq h (hk' n hn)
  have ok := le.trans hk
  have f : ∃ n, β ≤ C δ n := ⟨k,by rw [same k le_rfl]; exact ok⟩
  have g : ∃ n, β ≤ guess d δ n := ⟨k,ok⟩
  simp only [height,f,g,↓reduceDIte]
  apply le_antisymm
  · apply Nat.find_min' f
    rw [same _ (Nat.find_min' g ok)]
    exact Nat.find_spec g
  · apply Nat.find_min' g
    rw [← same _ (Nat.find_min' f (by rw [same k le_rfl]; exact ok))]
    exact Nat.find_spec f

variable {a b c : Ordinal.{0}} {X Y : Set c.ToType} {C : LadderTable}

def Locks (d : Mark) (X Y : Set c.ToType) (a : Ordinal.{0}) : Prop :=
  ∃ γ, Locked d (otp Y a) γ ∧ ∀ x ∈ proj X a, otp Y x.toOrd.val ≤ γ

theorem sameHeights {d : Mark} (h : Agrees d C (otp Y a))
    (s : Locks d X Y a) (n : ℕ) :
    imageHeights C X Y a n = imageHeights (guess d) X Y a n := by
  obtain ⟨_,fixed,bound⟩ := s
  ext m
  apply and_congr Iff.rfl
  exact exists_congr fun x => and_congr_right fun hx => by rw [rigid fixed h (bound x hx)]

def Ready (d : Mark) (a b : Ordinal.{0}) (X Y : Set c.ToType) : Prop :=
  Locked d (otp Y ω₁) (otp X ω₁) ∧ Locks d X Y a ∧ Locks d X Y b ∧ Locks d X Y c

def Yes (d : Mark) (a b : Ordinal.{0}) (hc : ω₁ < c) (X Y : Set c.ToType) (u : Word) :=
  Ready d a b X Y ∧ Pass (guess d) a b hc X Y u

theorem stable {d : Mark} (h : Ready d a b X Y) (hc : ω₁ < c)
    (hμ : Agrees d C (otp Y ω₁)) (ha : Agrees d C (otp Y a))
    (hb : Agrees d C (otp Y b)) (hl : Agrees d C (otp Y c)) (u : Word) :
    Pass C a b hc X Y u ↔ Pass (guess d) a b hc X Y u := by
  simp only [Pass,oscillation,rigid h.1 hμ (le_refl _),sameHeights ha h.2.1,
    sameHeights hb h.2.2.1,sameHeights hl h.2.2.2]

variable {P : Type u} {d : P → Mark} {G : Set P}

structure Reads (G : Set P) (d : P → Mark) (C : LadderTable) : Prop where
  link : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, d p ≤ d r ∧ d q ≤ d r
  agree : ∀ p ∈ G, ∀ δ < ω₁, LadderAt C δ → Agrees (d p) C δ
  decide : ∀ δ < ω₁, LadderAt C δ → ∀ n, ∃ p ∈ G, d p δ n (C δ n)

theorem Reads.initial (r : Reads G d C) {δ} (lt : δ < ω₁) (ok : LadderAt C δ)
    (k : ℕ) : ∃ p ∈ G, ∀ n ≤ k, d p δ n (C δ n) := by
  induction k with
  | zero =>
    obtain ⟨p,hp,h⟩ := r.decide _ lt ok 0
    exact ⟨p,hp,by simpa⟩
  | succ k ih =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,f⟩ := r.decide _ lt ok (k+1)
    obtain ⟨z,hz,a,b⟩ := r.link _ hp _ hq
    refine ⟨z,hz,?_⟩
    intro n hn
    rcases hn.eq_or_lt with e|l
    · subst n; exact b _ _ _ f
    exact a _ _ _ (h _ (Nat.le_of_lt_succ l))

theorem Reads.enough (r : Reads G d C) {δ γ} (lt : δ < ω₁) (ok : LadderAt C δ)
    (low : γ < δ) :
    ∃ p ∈ G, ∀ q ∈ G, d p ≤ d q → Locked (d q) δ γ := by
  obtain ⟨k,hk⟩ := ok.2.2 _ low
  obtain ⟨p,hp,m⟩ := r.initial lt ok k
  refine ⟨p,hp,?_⟩
  intro q hq e
  have all (j) (l : j ≤ k) : ∃ ξ, d q δ j ξ := ⟨_,e _ _ _ (m j l)⟩
  exact ⟨k,hk.trans_eq (guess_eq (r.agree q hq _ lt ok) (all k le_rfl)),all⟩

theorem Reads.projection (r : Reads G d C) (cnt : Y.Countable)
    (lt : CutBound X Y a) (ok : LadderAt C (otp Y a)) :
    ∃ p ∈ G, ∀ q ∈ G, d p ≤ d q → Locks (d q) X Y a := by
  obtain ⟨y,hy,bound⟩ := lt
  obtain ⟨p,hp,paid⟩ := r.enough (count_cut cnt _) ok (rank_lt hy)
  exact ⟨p,hp,fun q hq le => ⟨_,paid q hq le,fun x hx =>
    type_mono (fun _ hb => ⟨hb.1,hb.2.trans (bound x hx)⟩ :
      proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)⟩⟩

theorem Reads.pass_iff (r : Reads G d C) (cnt : Y.Countable) (hc : ω₁ < c)
    (pair : PairOK C a b X Y) (u : Word) :
    Pass C a b hc X Y u ↔ ∃ p ∈ G, Yes (d p) a b hc X Y u := by
  have iff' (p) (h : p ∈ G) (s : Ready (d p) a b X Y) := stable s hc
    (r.agree p h _ (count_cut cnt _) pair.ladder)
    (r.agree p h _ (count_cut cnt _) pair.firstL)
    (r.agree p h _ (count_cut cnt _) pair.secondL)
    (r.agree p h _ (count_cut cnt _) pair.thirdL) u
  constructor
  · intro test
    obtain ⟨p,hp,h₁⟩ := r.enough (count_cut cnt _) pair.ladder pair.below
    obtain ⟨q,hq,h₂⟩ := r.projection cnt pair.first pair.firstL
    obtain ⟨z,hz,h₃⟩ := r.projection cnt pair.second pair.secondL
    obtain ⟨v,hv,h₄⟩ := r.projection cnt pair.third pair.thirdL
    obtain ⟨m,hm,pm,qm⟩ := r.link _ hp _ hq
    obtain ⟨n,hn,zn,vn⟩ := r.link _ hz _ hv
    obtain ⟨w,hw,mw,nw⟩ := r.link _ hm _ hn
    have h : Ready (d w) a b X Y := ⟨h₁ _ hw (pm.trans mw),h₂ _ hw (qm.trans mw),
      h₃ _ hw (zn.trans nw),h₄ _ hw (vn.trans nw)⟩
    exact ⟨w,hw,h,(iff' w hw h).mp test⟩
  · rintro ⟨p,hp,s,test⟩
    exact (iff' p hp s).mpr test

end Mark
end
end Moore.Reading
