import Moore.Strategy

/-!
# Extracting the finite patterns from play

After one initial round and N coding rounds, request one last round past the
closure of all points chosen so far. Its payoff applies to that smaller
closure by monotonicity. This puts every closure point in a displayed interval.
-/
namespace Moore.Game

open Moore.Reading Set Ordinal Cardinal

variable {A B C ι : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {U : Hull A B C} {M : Domain A B C} {S : Strategy U} {ν : I}
  {s : Position A B C} {N : ℕ} {u : ℕ → Bool} {H : Heights ι M}

structure Log (D : Set A) (t : Track A) (N : ℕ) where
  first : A
  last : A
  lo : ℕ → A
  hi : ℕ → A
  firstIn : first ∈ D
  lastIn : last ∈ D
  loIn : ∀ i < N, lo i ∈ D
  hiIn : ∀ i < N, hi i ∈ D
  leLast : ∀ i < N, hi i ≤ last
  eqLast : t.last = some last
  cover : ∀ x ∉ t.gaps, x < last → x < first ∨ ∃ i < N, lo i ≤ x ∧ x < hi i
  hit : ∀ i < N, ∃ x ∈ t.pts, lo i ≤ x ∧ x < hi i

namespace Log

variable {D : Set A} {t : Track A} {l p e : A}

def init (l p : A) (he : e ∈ D) : Log D (Track.empty.add l p e) 0 where
  first := e
  last := e
  lo := fun _ => e
  hi := fun _ => e
  firstIn := he
  lastIn := he
  loIn := fun _ h => (Nat.not_lt_zero _ h).elim
  hiIn := fun _ h => (Nat.not_lt_zero _ h).elim
  leLast := fun _ h => (Nat.not_lt_zero _ h).elim
  eqLast := rfl
  cover := fun _ _ h => Or.inl h
  hit := fun _ h => (Nat.not_lt_zero _ h).elim

def append (L : Log D t N) (hl : l ∈ D) (he : e ∈ D)
    (h : L.last ≤ l) (hp : l ≤ p) (hpe : p < e) : Log D (t.add l p e) (N+1) where
  first := L.first
  last := e
  lo i := if i = N then l else L.lo i
  hi i := if i = N then e else L.hi i
  firstIn := L.firstIn
  lastIn := he
  loIn := by
    intro i hi
    split
    · exact hl
    · exact L.loIn i (by omega)
  hiIn := by
    intro i hi
    split
    · exact he
    · exact L.hiIn i (by omega)
  leLast := by
    intro i hi
    split
    · exact le_rfl
    · exact (L.leLast i (by omega)).trans ((h.trans hp).trans hpe.le)
  eqLast := rfl
  cover := by
    intro x hx hxe
    by_cases hxl : x < L.last
    · rcases L.cover x (fun hg => hx (Or.inl hg)) hxl with h0|⟨i,hi,hl',hh'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i,by omega,by simpa [hi.ne] using hl',by simpa [hi.ne] using hh'⟩
    · have hlx : l ≤ x := le_of_not_gt fun hlt =>
        hx (Or.inr ⟨L.last,L.eqLast,le_of_not_gt hxl,hlt⟩)
      exact Or.inr ⟨N,by omega,by simpa using hlx,by simpa using hxe⟩
  hit := by
    intro i hi
    by_cases h' : i = N
    · subst i
      exact ⟨p,mem_insert _ _,by simpa using hp,by simpa using hpe⟩
    obtain ⟨x,hx,hlx,hxh⟩ := L.hit i (by omega)
    exact ⟨x,mem_insert_of_mem _ hx,by simpa [h'] using hlx,by simpa [h'] using hxh⟩

/-- The new gap, formed by an arbitrary final request above X, certifies
coverage of X by the previously determined intervals. -/
theorem windows (L : Log D t N) {X : Set A} (hext : t.pts ⊆ X)
    (hb : ∀ x ∈ X, x < l) (hg : ∀ x ∈ X, x ∉ (t.add l p e).gaps) :
    Windows X N L.first L.lo L.hi := by
  constructor
  · intro x hx
    apply L.cover x (fun h => hg x hx (Or.inl h))
    exact lt_of_not_ge fun h => hg x hx (Or.inr ⟨L.last,L.eqLast,h,hb x hx⟩)
  · intro i hi
    obtain ⟨x,hx,hlt,hgt⟩ := L.hit i hi
    exact ⟨x,hext hx,hlt,hgt⟩

end Log

structure Pattern (H : Heights ι M) (ν : I) (u : ℕ → Bool) (s : Position A B C)
    (N : ℕ) where
  a : Log M.a s.1 N
  b : Log M.b s.2.1 N
  c : Log M.c s.2.2 N
  cut : ∀ t, H.a.h t a.first < H.mu.h t ν ∧ H.b.h t b.first < H.mu.h t ν ∧
    H.c.h t c.first < H.mu.h t ν
  start : ∀ t i, i < N → H.mu.h t ν ≤ H.a.h t (a.lo i)
  sep : ∀ t, Separated N u (H.a.h t ∘ a.lo) (H.a.h t ∘ a.hi)
    (H.b.h t ∘ b.lo) (H.b.h t ∘ b.hi) (H.c.h t ∘ c.lo) (H.c.h t ∘ c.hi)

def Pattern.append (L : Pattern H ν u s N) {l p e : Triple A B C}
    (hl : M.Has l) (he : M.Has e) (hp : l ≤ p) (hpe : Below p e)
    (d : Codes H ν (u N) (L.a.last,L.b.last,L.c.last) l e) :
    Pattern H ν u (play s l p e) (N+1) where
  a := L.a.append hl.1 he.1 d.next.1 hp.1 hpe.1
  b := L.b.append hl.2.1 he.2.1 d.next.2.1 hp.2.1 hpe.2.1
  c := L.c.append hl.2.2 he.2.2 d.next.2.2 hp.2.2 hpe.2.2
  cut := L.cut
  start := by
    intro t i hi
    by_cases h : i = N
    · simpa [Log.append,h] using d.start t
    · simpa [Log.append,h] using L.start t i (by omega)
  sep := by
    intro t
    constructor
    · intro i hi j hj hij
      have hi' : i < N := by omega
      by_cases h : j = N
      · have hle := max_le_max
          (H.b.mono t (L.b.hiIn i hi') L.b.lastIn (L.b.leLast i hi'))
          (H.c.mono t (L.c.hiIn i hi') L.c.lastIn (L.c.leLast i hi'))
        simpa [Log.append,hi'.ne,h] using hle.trans_lt (d.sep t)
      · simpa [Log.append,hi'.ne,h] using (L.sep t).sep i hi' j (by omega) hij
    · intro i hi
      by_cases h : i = N
      · simpa [Log.append,h] using d.y t
      · simpa [Log.append,h] using (L.sep t).y i (by omega)
    · intro i hi
      by_cases h : i = N
      · simpa [Log.append,h] using d.z t
      · simpa [Log.append,h] using (L.sep t).z i (by omega)
    · intro i hi
      by_cases h : i = N
      · simpa [Log.append,h] using d.order t
      · simpa [Log.append,h] using (L.sep t).bit i (by omega)

theorem Inside.pattern [Finite ι] (J : Inside S M) (H : Heights ι M) (u : ℕ → Bool)
    (hν : ν ∈ M.mu) (win : ∀ n, Good (U.wins ν) initial n)
    (cut : ∀ t, H.a.h t S.first.1 < H.mu.h t ν ∧ H.b.h t S.first.2.1 < H.mu.h t ν ∧
      H.c.h t S.first.2.2 < H.mu.h t ν) (N n : ℕ) :
    ∃ s, M.Built s ∧ Good (U.wins ν) s n ∧ Nonempty (Pattern H ν u s N) := by
  induction N generalizing n with
  | zero =>
    obtain ⟨h1,h2⟩ := J.moves (n := n) hν .initial J.origin
    obtain ⟨_,_,hw⟩ := S.respond _ _ _ S.origin (win (n+1))
    refine ⟨_,.next .initial J.origin h1 h2,hw,⟨⟨Log.init _ _ h2.1,
      Log.init _ _ h2.2.1,Log.init _ _ h2.2.2,?_,fun _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩⟩⟩
    · intro t
      have hb := S.boundFirst ν n
      exact ⟨(H.a.mono t h2.1 J.first.1 hb.1).trans_lt (cut t).1,
        (H.b.mono t h2.2.1 J.first.2.1 hb.2.1).trans_lt (cut t).2.1,
        (H.c.mono t h2.2.2 J.first.2.2 hb.2.2).trans_lt (cut t).2.2⟩
    · intro t
      constructor <;> intro i hi <;> exact (Nat.not_lt_zero _ hi).elim
  | succ N ih =>
    obtain ⟨s,hs,hg,⟨L⟩⟩ := ih (n+1)
    have hp : M.Has (L.a.last,L.b.last,L.c.last) := ⟨L.a.lastIn,L.b.lastIn,L.c.lastIn⟩
    obtain ⟨l,p,e,hl,hp',he,hle,hlt,hw,d⟩ := J.coding H hν hs hg hp (u N)
    exact ⟨_,.next hs hl hp' he,hw,⟨L.append hl he hle hlt d⟩⟩

/-- Extensivity and monotonicity when adding one point on each cut. -/
structure Extensive (U : Hull A B C) : Prop where
  extendsMu : ∀ ν x y z, Iio ν ⊆ U.mu ν x y z
  extendsA : ∀ ν x y z, x ⊆ U.a ν x y z
  extendsB : ∀ ν x y z, y ⊆ U.b ν x y z
  extendsC : ∀ ν x y z, z ⊆ U.c ν x y z
  mono : ∀ ν x y z a b c,
    U.mu ν x y z ⊆ U.mu ν (insert a x) (insert b y) (insert c z) ∧
    U.a ν x y z ⊆ U.a ν (insert a x) (insert b y) (insert c z) ∧
    U.b ν x y z ⊆ U.b ν (insert a x) (insert b y) (insert c z) ∧
    U.c ν x y z ⊆ U.c ν (insert a x) (insert b y) (insert c z)

/-- Countable closures of internal finite configurations stay inside M. -/
def Internal (U : Hull A B C) (M : Domain A B C) : Prop :=
  ∀ ν ∈ M.mu, ∀ s, M.Built s →
    U.a ν s.1.pts s.2.1.pts s.2.2.pts ⊆ M.a ∧
    U.b ν s.1.pts s.2.1.pts s.2.2.pts ⊆ M.b ∧
    U.c ν s.1.pts s.2.1.pts s.2.2.pts ⊆ M.c

theorem Domain.Built.finite (h : M.Built s) :
    s.1.pts.Finite ∧ s.2.1.pts.Finite ∧ s.2.2.pts.Finite := by
  induction h with
  | initial => exact ⟨finite_empty,finite_empty,finite_empty⟩
  | next _ _ _ _ ih => exact ⟨ih.1.insert _,ih.2.1.insert _,ih.2.2.insert _⟩

theorem count_bound {X : Set A} (h : ℵ₁ < Order.cof A) (hc : X.Countable) :
    ∃ l, ∀ p ∈ X, p < l :=
  not_isCofinal_iff.mp fun hu => (aleph0_lt_aleph_one.trans h).not_ge
    ((Order.cof_le hu).trans (mk_le_aleph0_iff.mpr hc.to_subtype))

theorem Pattern.finish (K : Sizes A B C) (E : Extensive U) (L : Pattern H ν u s N)
    (hs : M.Built s) (hg : Good (U.wins ν) s 1) :
    U.mu ν s.1.pts s.2.1.pts s.2.2.pts = Iio ν ∧
    Windows (U.a ν s.1.pts s.2.1.pts s.2.2.pts) N L.a.first L.a.lo L.a.hi ∧
    Windows (U.b ν s.1.pts s.2.1.pts s.2.2.pts) N L.b.first L.b.lo L.b.hi ∧
    Windows (U.c ν s.1.pts s.2.1.pts s.2.2.pts) N L.c.first L.c.lo L.c.hi := by
  obtain ⟨_,ha,hb,hc⟩ := U.small hs.finite.1 hs.finite.2.1 hs.finite.2.2
  obtain ⟨x,hx⟩ := count_bound K.a (ha.count ν)
  obtain ⟨y,hy⟩ := count_bound K.largeB (hb.count ν)
  obtain ⟨z,hz⟩ := count_bound K.largeC (hc.count ν)
  obtain ⟨p,e,_,_,hb'⟩ := hg x
  obtain ⟨q,f,_,_,hc'⟩ := hb' y
  obtain ⟨r,g,_,_,hw⟩ := hc' z
  obtain ⟨hm,ha',hb'',hc''⟩ := E.mono ν s.1.pts s.2.1.pts s.2.2.pts p q r
  change U.wins ν (play s (x,y,z) (p,q,r) (e,f,g)) at hw
  exact ⟨Subset.antisymm (hm.trans hw.1) (E.extendsMu _ _ _ _),
    L.a.windows (p := p) (e := e) (E.extendsA _ _ _ _) hx
      (fun a h => hw.2.1 a (ha' h)),
    L.b.windows (p := q) (e := f) (E.extendsB _ _ _ _) hy
      (fun b h => hw.2.2.1 b (hb'' h)),
    L.c.windows (p := r) (e := g) (E.extendsC _ _ _ _) hz
      (fun c h => hw.2.2.2 c (hc'' h))⟩

/-- The finite-game oscillation theorem, for arbitrary external scales.
The witness consists of a single internally generated position and its
countable ordinal. Every scale reads the same desired real at its own cutoff. -/
theorem simultaneous [Finite ι] (K : Sizes A B C) (E : Extensive U)
    (J : Inside S M) (T : Internal U M) (H : Heights ι M) (u : ℕ → Bool) :
    ∃ ν ∈ M.mu, ∃ s, M.Built s ∧ U.mu ν s.1.pts s.2.1.pts s.2.2.pts = Iio ν ∧
      ∀ t k, k < H.mu.h t ν →
        Scan.read (post (U.a ν s.1.pts s.2.1.pts s.2.2.pts) (H.a.h t) (H.mu.h t ν))
          (post (U.b ν s.1.pts s.2.1.pts s.2.2.pts) (H.b.h t) (H.mu.h t ν))
          (post (U.c ν s.1.pts s.2.1.pts s.2.2.pts) (H.c.h t) (H.mu.h t ν))
          k = some (u k) := by
  obtain ⟨ν,hν,hw,hcut⟩ := J.start H
  obtain ⟨N,hN⟩ := (finite_range (fun t => H.mu.h t ν)).bddAbove
  obtain ⟨s,hs,hg,⟨L⟩⟩ := J.pattern H u hν hw hcut N 1
  obtain ⟨hm,wa,wb,wc⟩ := L.finish K E hs hg
  obtain ⟨ia,ib,ic⟩ := T ν hν s hs
  refine ⟨ν,hν,s,hs,hm,?_⟩
  intro t k hk
  obtain ⟨a,b,c⟩ := L.cut t
  have sa := wa.segments ia (H.a.mono t) L.a.firstIn L.a.loIn L.a.hiIn a (L.start t)
  have he (i : ℕ) (hi : i < N) : H.mu.h t ν ≤ H.a.h t (L.a.hi i) := by
    obtain ⟨p,_,hl,hh⟩ := L.a.hit i hi
    exact (L.start t i hi).trans
      (H.a.mono t (L.a.loIn i hi) (L.a.hiIn i hi) (hl.trans hh.le))
  have sb := wb.segments ib (H.b.mono t) L.b.firstIn L.b.loIn L.b.hiIn b
    (fun i hi => (he i hi).trans ((L.sep t).y i hi).le)
  have sc := wc.segments ic (H.c.mono t) L.c.firstIn L.c.loIn L.c.hiIn c
    (fun i hi => (he i hi).trans ((L.sep t).z i hi).le)
  exact ((L.sep t).toRounds sa sb sc).realize (hk.trans_le (hN ⟨t,rfl⟩))

end Moore.Game
