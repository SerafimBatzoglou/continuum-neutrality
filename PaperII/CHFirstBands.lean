import PaperII.CHFirstNormal

/-! # Terminal patterns from extensions at the three cardinals

A fixed point is present in every intermediate model. A blocked height
is excluded from every later extension. Extending at one cardinal
moves only its own upper bound. The other two upper bounds persist.
-/
namespace PaperII.CHFirst
open Set Moore Moore.Reading
open scoped Classical
noncomputable section

structure Field (Z : Type) where
  possible : Z → Fin 3 → Set ℕ
  fixed : Z → Fin 3 → Set ℕ
  blocked : Z → Fin 3 → ℕ → Prop
  safe : ∀ z i n, blocked z i n → n ∉ possible z i
  bound : ∀ z i, ∃ n, ∀ k ∈ possible z i, k < n

namespace Field
variable {Z : Type} (B : Field Z) {z u : Z} {i j : Fin 3} {N d l h : ℕ}

def Below (z : Z) (i : Fin 3) (n : ℕ) := ∀ k ∈ B.possible z i, k < n

structure Shift (z u : Z) (i : Fin 3) (l h : ℕ) : Prop where
  kept : ∀ j, B.fixed z j ⊆ B.fixed u j
  preserved : ∀ j k, B.blocked z j k → B.blocked u j k
  other : ∀ j, i ≠ j → ∀ k, B.Below z j k → B.Below u j k
  point : l ∈ B.fixed u i
  blocked : ∀ k < l, B.Below z i k → B.blocked u i k
  top : B.Below u i (h+1)
  le : l ≤ h

def Available [Preorder Z] (B : Field Z) := ∀ z i n, ∃ u ≥ z, ∃ l > n, ∃ h, B.Shift z u i l h

variable (B : Field Z)
structure Bands (z : Z) (i : Fin 3) (d N : ℕ) (lo hi : ℕ → ℕ) : Prop where
  miss : ∀ k ≥ d, B.blocked z i k ∨ B.Below z i k ∨ ∃ j < N, lo j ≤ k ∧ k ≤ hi j
  hit : ∀ j < N, d ≤ lo j ∧ lo j ∈ B.fixed z i ∧ lo j ≤ hi j

def snoc (v : ℕ → ℕ) (N k : ℕ) := fun j => if j = N then k else v j

variable {B} {lo hi : ℕ → ℕ}

theorem Bands.start (k : B.Below z i d) : B.Bands z i d 0 lo hi :=
  ⟨fun _ a => .inr (.inl fun _ b => (k _ b).trans_le a),
    fun _ l => (Nat.not_lt_zero _ l).elim⟩

theorem Bands.other (a : B.Bands z j d N lo hi) (e : B.Shift z u i l h) (n : i ≠ j) :
    B.Bands u j d N lo hi := by
  refine ⟨fun k v => (a.miss _ v).imp (e.preserved _ _) (Or.imp_left (e.other _ n _)),?_⟩
  intro k g
  obtain ⟨d,l,b⟩ := a.hit _ g
  exact ⟨d,e.kept _ l,b⟩

theorem Bands.more (a : B.Bands z i d N lo hi) (e : B.Shift z u i l h) (v : d ≤ l) :
    B.Bands u i d (N+1) (snoc lo N l) (snoc hi N h) := by
  refine ⟨?_,?_⟩
  · intro k g
    rcases lt_or_ge h k with m|m
    · exact .inr (.inl fun _ b => (e.top _ b).trans_le m)
    rcases le_or_gt l k with w|w
    · exact .inr (.inr ⟨N,by omega,by simpa [snoc] using w,by simpa [snoc] using m⟩)
    rcases a.miss _ g with b|b|⟨r,y,f,t⟩
    · exact .inl (e.preserved _ _ b)
    · exact .inl (e.blocked _ w b)
    exact .inr (.inr ⟨r,by omega,by simpa [snoc,y.ne] using f,by simpa [snoc,y.ne] using t⟩)
  intro k g
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ g) with rfl|y
  · simpa [snoc] using And.intro v (And.intro e.point e.le)
  obtain ⟨w,m,b⟩ := a.hit k y
  simpa [snoc,y.ne] using And.intro w (And.intro (e.kept _ m) b)

theorem Bands.segments (a : B.Bands z i d N lo hi) {v : Set ℕ}
    (s : B.fixed z i ⊆ v) (t : v ⊆ B.possible z i) :
    Segments (Reverse.tail v d) N lo hi := by
  refine ⟨?_,?_⟩
  · rintro k ⟨g,w⟩
    rcases a.miss k g with m|m|m
    · exact (B.safe _ _ _ m (t w)).elim
    · exact (lt_irrefl _ (m k (t w))).elim
    exact m
  intro j n
  obtain ⟨g,w,y⟩ := a.hit j n
  exact ⟨_,⟨g,s w⟩,le_rfl,y⟩

end Field

namespace Field
variable {Z : Type} {B : Field Z} {w : ℕ → Bool} {N : ℕ} {xl xh yl yh zl zh : ℕ → ℕ}

theorem sep_more (s : Separated N w xl xh yl yh zl zh) (a b c d e f : ℕ)
    (m : ∀ j < N, max (yh j) (zh j) < a)
    (k : b < c) (l : b < e) (g : if w N then f < c else d < e) :
    Separated (N+1) w (snoc xl N a) (snoc xh N b)
      (snoc yl N c) (snoc yh N d) (snoc zl N e) (snoc zh N f) := by
  constructor
  · intro i hi j hj ij
    have y : i < N := by omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · simpa [snoc,y.ne] using m i y
    simpa [snoc,y.ne,h.ne] using s.sep i y j h ij
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · simpa [snoc] using k
    simpa [snoc,h.ne] using s.y i h
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · simpa [snoc] using l
    simpa [snoc,h.ne] using s.z i h
  intro i hi
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
  · simpa [snoc] using g
  simpa [snoc,h.ne] using s.bit i h

def Prepared (B : Field Z) (z : Z) (m N : ℕ) (w : ℕ → Bool) :=
  ∃ xl xh yl yh zl zh, B.Bands z 0 m N xl xh ∧ B.Bands z 1 m N yl yh ∧
    B.Bands z 2 m N zl zh ∧ Separated N w xl xh yl yh zl zh ∧
    ∃ k, m ≤ k ∧ ∀ i < N, max (yh i) (zh i) ≤ k

variable [Preorder Z] {z : Z} {m : ℕ}

theorem Prepared.add (h : B.Prepared z m N w) (a : B.Available) :
    ∃ u ≥ z, B.Prepared u m (N+1) w := by
  obtain ⟨xl,xh,yl,yh,zl,zh,X,Y,Z',s,k,mk,kb⟩ := h
  obtain ⟨x,l,i,ki,b,t⟩ := a z 0 k
  have rx := X.more t (mk.trans ki.le)
  have ry := Y.other t (by decide)
  have rz := Z'.other t (by decide)
  have mb := mk.trans (ki.le.trans t.le)
  have end' (y z) : ∃ r, m ≤ r ∧ ∀ j < N+1,
      max (snoc yh N y j) (snoc zh N z j) ≤ r := by
    refine ⟨max k (max y z),mk.trans (le_max_left ..),?_⟩
    intro j d
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ d) with rfl|g
    · simp [snoc]
    simpa [snoc,g.ne] using (kb _ g).trans (le_max_left k (max y z))
  cases h : w N with
  | false =>
    obtain ⟨y,e,j,bj,c,u⟩ := a x 1 b
    obtain ⟨r,f,n,cn,d,v⟩ := a y 2 c
    exact ⟨r,l.trans (e.trans f),_,_,_,_,_,_,
      (rx.other u (by decide)).other v (by decide),
      (ry.more u (mb.trans bj.le)).other v (by decide),
      (rz.other u (by decide)).more v (mb.trans (bj.le.trans (u.le.trans cn.le))),
      sep_more s i b j c n d (fun _ m => (kb _ m).trans_lt ki) bj
        (bj.trans_le (u.le.trans cn.le)) (by simpa [h] using cn),end' c d⟩
  | true =>
    obtain ⟨y,e,n,bn,d,u⟩ := a x 2 b
    obtain ⟨r,f,j,dj,c,v⟩ := a y 1 d
    exact ⟨r,l.trans (e.trans f),_,_,_,_,_,_,
      (rx.other u (by decide)).other v (by decide),
      (ry.other u (by decide)).more v (mb.trans (bn.le.trans (u.le.trans dj.le))),
      (rz.more u (mb.trans bn.le)).other v (by decide),
      sep_more s i b j c n d (fun _ m => (kb _ m).trans_lt ki)
        (bn.trans_le (u.le.trans dj.le)) bn (by simpa [h] using dj),end' c d⟩

end Field

namespace Field
variable {Z : Type} [Preorder Z] {B : Field Z}

theorem realize (a : B.Available) (z : Z) (N : ℕ) (w : ℕ → Bool) :
    ∃ u ≥ z, ∀ (x : Fin 3 → Set ℕ), (∀ i, B.fixed u i ⊆ x i) →
      (∀ i, x i ⊆ B.possible u i) →
      ∀ k < N, ∃ f, Neutral.ACode.RevBit (x 0) (x 1) (x 2) k (w k) f := by
  obtain ⟨d,b⟩ := B.bound z 0
  obtain ⟨e,c⟩ := B.bound z 1
  obtain ⟨f,h⟩ := B.bound z 2
  let m := max d (max e f)
  have step (n) : ∃ u ≥ z, B.Prepared u m n (Reverse.mirror w N) := by
    induction n with
    | zero =>
      let o := fun _ : ℕ => 0
      exact ⟨z,le_rfl,o,o,o,o,o,o,
        Bands.start (fun _ l => (b _ l).trans_le (le_max_left ..)),
        Bands.start (fun _ l => (c _ l).trans_le ((le_max_left ..).trans (le_max_right ..))),
        Bands.start (fun _ l => (h _ l).trans_le ((le_max_right ..).trans (le_max_right ..))),
        ⟨by simp,by simp,by simp,by simp⟩,m,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨v,l,s⟩ := ih
      obtain ⟨y,k,t⟩ := s.add a
      exact ⟨y,l.trans k,t⟩
  obtain ⟨u,l,_,_,_,_,_,_,X,Y,Z',p,_⟩ := step N
  exact ⟨u,l,fun _ s t _ k => Reverse.realize
    (p.toRounds (X.segments (s _) (t _)) (Y.segments (s _) (t _))
      (Z'.segments (s _) (t _))) k⟩

end Field

end
end PaperII.CHFirst
