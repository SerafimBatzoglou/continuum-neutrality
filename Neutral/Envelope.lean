import Mathlib.Order.Lattice.Nat
import Moore.GameClosure
/-! Reducing arbitrary uniformly controlled height families to sixteen
simultaneous scales in Moore's verified finite game. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Set
noncomputable section
variable {A B C ι : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {D : Set A} {H : Scale ι A D}

structure Uniform (H : Scale ι A D) : Prop where
  bounded : ∀ x ∈ D, BddAbove (range fun i => H.h i x)
  grow : ∀ n, ∃ x ∈ D, ∀ i, n < H.h i x

namespace Uniform
variable [Nonempty ι] (W : Uniform H)

def box : Scale Bool A D where
  h p x := if p then sSup (range fun i => H.h i x) else sInf (range fun i => H.h i x)
  mono := by
    intro p x hx y hy le
    cases p
    · simp only [Bool.false_eq_true,ite_false]
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨i,rfl⟩
      exact (csInf_le' (s := range fun i => H.h i x) (mem_range_self i)).trans (H.mono i hx hy le)
    · simp only [ite_true]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨i,rfl⟩
      exact (H.mono i hx hy le).trans (le_csSup (W.bounded y hy) (mem_range_self i))
  unbounded := by
    intro p n
    obtain ⟨x,hx,h⟩ := W.grow n
    refine ⟨x,hx,?_⟩
    cases p
    · simp only [Bool.false_eq_true,ite_false]
      apply Nat.succ_le_iff.mp
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨i,rfl⟩
      exact h i
    · simp only [ite_true]
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact (h i).trans_le (le_csSup (W.bounded x hx) (mem_range_self i))

theorem low (i : ι) (x : A) : W.box.h false x ≤ H.h i x :=
  csInf_le' (s := range fun i => H.h i x) (mem_range_self i)
theorem high (i : ι) {x : A} (h : x ∈ D) : H.h i x ≤ W.box.h true x :=
  le_csSup (W.bounded x h) (mem_range_self i)

def reindex {J : Type} (f : J → Bool) : Scale J A D where
  h i := W.box.h (f i)
  mono i := W.box.mono (f i)
  unbounded i := W.box.unbounded (f i)

end Uniform

variable {M : Domain A B C} {T : Heights ι M}

structure Control (T : Heights ι M) : Prop where
  mu : Uniform T.mu
  a : Uniform T.a
  b : Uniform T.b
  c : Uniform T.c

abbrev Poles := Bool × Bool × Bool × Bool

namespace Control
variable [Nonempty ι] (W : Control T)

def grid : Heights Poles M where
  mu := W.mu.reindex (·.1)
  a := W.a.reindex (·.2.1)
  b := W.b.reindex (·.2.2.1)
  c := W.c.reindex (·.2.2.2)

def transfer {ν : I} {u : ℕ → Bool} {s : Position A B C} {N : ℕ}
    (L : Pattern W.grid ν u s N) (h : ν ∈ M.mu) : Pattern T ν u s N where
  a := L.a
  b := L.b
  c := L.c
  cut t := by
    obtain ⟨a,b,c⟩ := L.cut (false,true,true,true)
    exact ⟨lt_of_le_of_lt (W.a.high t L.a.firstIn) (a.trans_le (W.mu.low t ν)),
      lt_of_le_of_lt (W.b.high t L.b.firstIn) (b.trans_le (W.mu.low t ν)),
      lt_of_le_of_lt (W.c.high t L.c.firstIn) (c.trans_le (W.mu.low t ν))⟩
  start t i hi := (W.mu.high t h).trans
    ((L.start (true,false,false,false) i hi).trans (W.a.low t _))
  sep t := by
    constructor
    · intro i hi j hj l
      exact (max_le_max (W.b.high t (L.b.hiIn i hi)) (W.c.high t (L.c.hiIn i hi))).trans_lt
        (((L.sep (false,false,true,true)).sep i hi j hj l).trans_le (W.a.low t _))
    · intro i hi
      exact (W.a.high t (L.a.hiIn i hi)).trans_lt
        (((L.sep (false,true,false,false)).y i hi).trans_le (W.b.low t _))
    · intro i hi
      exact (W.a.high t (L.a.hiIn i hi)).trans_lt
        (((L.sep (false,true,false,false)).z i hi).trans_le (W.c.low t _))
    · intro i hi
      split
      next h =>
        have p := (L.sep (false,false,false,true)).bit i hi
        simp only [h] at p
        exact (W.c.high t (L.c.hiIn i hi)).trans_lt (p.trans_le (W.b.low t _))
      next h =>
        have p := (L.sep (false,false,true,false)).bit i hi
        simp only [h] at p
        exact (W.b.high t (L.b.hiIn i hi)).trans_lt (p.trans_le (W.c.low t _))

/-- The finishing steps use the transferred pattern in Moore.Play. -/
theorem simultaneous {U : Hull A B C} {S : Strategy U} (K : Sizes A B C) (E : Extensive U)
    (J : Inside S M) (T : Internal U M) (H : Heights ι M) (w : Control H) (u : ℕ → Bool) :
    ∃ ν ∈ M.mu, ∃ s, M.Built s ∧ U.mu ν s.1.pts s.2.1.pts s.2.2.pts = Iio ν ∧
      ∀ t k, k < H.mu.h t ν →
        Scan.read (post (U.a ν s.1.pts s.2.1.pts s.2.2.pts) (H.a.h t) (H.mu.h t ν))
          (post (U.b ν s.1.pts s.2.1.pts s.2.2.pts) (H.b.h t) (H.mu.h t ν))
          (post (U.c ν s.1.pts s.2.1.pts s.2.2.pts) (H.c.h t) (H.mu.h t ν))
          k = some (u k) := by
  obtain ⟨ν,hν,hw,hcut⟩ := J.start w.grid
  obtain ⟨N,hN⟩ := w.mu.bounded ν hν
  obtain ⟨s,hs,hg,⟨P⟩⟩ := J.pattern w.grid u hν hw hcut N 1
  let L := w.transfer P hν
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

end Control
end
end Neutral.Compact
