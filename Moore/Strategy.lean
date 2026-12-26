import Moore.Game

/-!
# Uniform strategies and the two possible orders of response heights

All moves and bounds in this module are chosen independently of the external
target and ladder family. This specifies exactly which data the elementary
model will need to be closed under.
-/
namespace Moore.Game

open Moore.Reading Set Ordinal Cardinal

variable {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]

theorem large_nonempty (h : ℵ₁ < Order.cof A) : Nonempty A :=
  mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans aleph0_lt_aleph_one).trans
    (h.trans_le (cof_bound A))).ne'

theorem large_pairs (h : ℵ₁ < Order.cof A) : #(I × ℕ) < Order.cof A := by
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,Branches.level_card,mk_nat]
  exact (mul_le_of_le aleph0_lt_aleph_one.le le_rfl aleph0_lt_aleph_one.le).trans_lt h

/-- A simultaneous choice of replies to a complete triple of requests.
Only the third endpoint's dependence on b will require a uniform bound. -/
structure Strategy (U : Hull A B C) where
  pick : I → I
  high : ∀ i, i < pick i
  win : ∀ i n, Good (U.wins (pick i)) initial n
  origin : Triple A B C
  point : I → ℕ → Position A B C → Triple A B C → Triple A B C
  endpoint : I → ℕ → Position A B C → Triple A B C → Triple A B C
  respond : ∀ ν n s l, Good (U.wins ν) s (n+1) →
    l ≤ point ν n s l ∧ Below (point ν n s l) (endpoint ν n s l) ∧
      Good (U.wins ν) (play s l (point ν n s l) (endpoint ν n s l)) n
  first : Triple A B C
  boundFirst : ∀ ν n, endpoint ν n initial origin ≤ first
  boundB : I → ℕ → Position A B C → A → C → C
  boundThird : ∀ ν n s a b c, (endpoint ν n s (a,b,c)).2.2 ≤ boundB ν n s a c
  sameA : ∀ ν n s a b c,
    (endpoint ν n s (a,b,c)).1 = (endpoint ν n s (a,origin.2)).1
  sameB : ∀ ν n s a b c,
    (endpoint ν n s (a,b,c)).2.1 = (endpoint ν n s (a,b,origin.2.2)).2.1

theorem strategy (U : Hull A B C) (K : Sizes A B C)
    [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C] :
    Nonempty (Strategy U) := by
  classical
  let _ := large_nonempty K.a
  let _ := large_nonempty K.largeB
  let _ := large_nonempty K.largeC
  choose pick hpick win using fun i => (U.club K).above i
  let origin : Triple A B C := (Classical.arbitrary _,Classical.arbitrary _,Classical.arbitrary _)
  have h (ν : I) (n : ℕ) (s : Position A B C) (a : A) :
      ∃ p e, Good (U.wins ν) s (n+1) → a ≤ p ∧ p < e ∧
        ∀ b, ∃ q f, b ≤ q ∧ q < f ∧
        ∀ c, ∃ r g, c ≤ r ∧ r < g ∧
          Good (U.wins ν) (play s (a,b,c) (p,q,r) (e,f,g)) n := by
    by_cases hg : Good (U.wins ν) s (n+1)
    · obtain ⟨p,e,hs⟩ := hg a
      exact ⟨p,e,fun _ => hs⟩
    · exact ⟨a,a,fun h => (hg h).elim⟩
  choose p e ha using h
  have h' (ν : I) (n : ℕ) (s : Position A B C) (a : A) (b : B) :
      ∃ q f, Good (U.wins ν) s (n+1) → b ≤ q ∧ q < f ∧
        ∀ c, ∃ r g, c ≤ r ∧ r < g ∧
          Good (U.wins ν) (play s (a,b,c) (p ν n s a,q,r) (e ν n s a,f,g)) n := by
    by_cases hg : Good (U.wins ν) s (n+1)
    · obtain ⟨q,f,hs⟩ := (ha ν n s a hg).2.2 b
      exact ⟨q,f,fun _ => hs⟩
    · exact ⟨b,b,fun h => (hg h).elim⟩
  choose q f hb using h'
  have h'' (ν : I) (n : ℕ) (s : Position A B C) (a : A) (b : B) (c : C) :
      ∃ r g, Good (U.wins ν) s (n+1) → c ≤ r ∧ r < g ∧
        Good (U.wins ν) (play s (a,b,c)
          (p ν n s a,q ν n s a b,r) (e ν n s a,f ν n s a b,g)) n := by
    by_cases hg : Good (U.wins ν) s (n+1)
    · obtain ⟨r,g,hs⟩ := (hb ν n s a b hg).2.2 c
      exact ⟨r,g,fun _ => hs⟩
    · exact ⟨c,c,fun h => (hg h).elim⟩
  choose r g hc using h''
  choose ub hub using fun ν n s a c => strict_bound K.c (fun b => g ν n s a b c)
  obtain ⟨x,hx⟩ := strict_bound (large_pairs K.a) (fun i => e i.1 i.2 initial origin.1)
  obtain ⟨y,hy⟩ := strict_bound (large_pairs K.largeB)
    (fun i => f i.1 i.2 initial origin.1 origin.2.1)
  obtain ⟨z,hz⟩ := strict_bound (large_pairs K.largeC)
    (fun i => g i.1 i.2 initial origin.1 origin.2.1 origin.2.2)
  refine ⟨⟨pick,hpick,win,origin,
    (fun ν n s l => (p ν n s l.1,q ν n s l.1 l.2.1,r ν n s l.1 l.2.1 l.2.2)),
    (fun ν n s l => (e ν n s l.1,f ν n s l.1 l.2.1,g ν n s l.1 l.2.1 l.2.2)),
    ?_,(x,y,z),fun ν n => ⟨(hx (ν,n)).le,(hy (ν,n)).le,(hz (ν,n)).le⟩,
    ub,fun ν n s a b c => (hub ν n s a c b).le,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩⟩
  rintro ν n s ⟨a,b,c⟩ hg
  obtain ⟨ap,pe,-⟩ := ha ν n s a hg
  obtain ⟨bq,qf,-⟩ := hb ν n s a b hg
  obtain ⟨cr,rg,hnext⟩ := hc ν n s a b c hg
  exact ⟨⟨ap,bq,cr⟩,⟨pe,qf,rg⟩,hnext⟩

/-- The four projections of the elementary set. -/
structure Domain (A B C : Type) where
  mu : Set I
  a : Set A
  b : Set B
  c : Set C

namespace Domain

variable (M : Domain A B C)

def Has (v : Triple A B C) : Prop := v.1 ∈ M.a ∧ v.2.1 ∈ M.b ∧ v.2.2 ∈ M.c

/-- All states reachable using parameters from the elementary set. -/
inductive Built : Position A B C → Prop where
  | initial : Built Moore.Game.initial
  | next {s l p e} : Built s → M.Has l → M.Has p → M.Has e → Built (play s l p e)

end Domain

variable {U : Hull A B C} {M : Domain A B C}

/-- Explicit Skolem closure assumptions. None depends on the heights or bits. -/
structure Inside (S : Strategy U) (M : Domain A B C) : Prop where
  nonempty : M.mu.Nonempty
  pick : ∀ i ∈ M.mu, S.pick i ∈ M.mu
  origin : M.Has S.origin
  first : M.Has S.first
  moves : ∀ {ν n s l}, ν ∈ M.mu → M.Built s → M.Has l →
    M.Has (S.point ν n s l) ∧ M.Has (S.endpoint ν n s l)
  bound : ∀ {ν n s a c}, ν ∈ M.mu → M.Built s → a ∈ M.a → c ∈ M.c →
    S.boundB ν n s a c ∈ M.c

variable {ι : Type}

/-- A finite family of unrelated external height functions. -/
structure Scale (ι A : Type) [LinearOrder A] (D : Set A) where
  h : ι → A → ℕ
  mono : ∀ t, MonotoneOn (h t) D
  unbounded : ∀ t k, ∃ x ∈ D, k < h t x

theorem Scale.high [Finite ι] {D : Set A} (H : Scale ι A D)
    {p : A} (hp : p ∈ D) (target : ι → ℕ) :
    ∃ x ∈ D, p ≤ x ∧ ∀ t, target t < H.h t x := by
  classical
  suffices ∀ s : Finset ι, ∃ x ∈ D, p ≤ x ∧ ∀ t ∈ s, target t < H.h t x by
    let _ := Fintype.ofFinite ι
    obtain ⟨x,hx,hp,h⟩ := this Finset.univ
    exact ⟨x,hx,hp,fun t => h t (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,hp,le_rfl,by simp⟩
  | @insert t s ht ih =>
    obtain ⟨x,hx,hpx,h⟩ := ih
    obtain ⟨y,hy,hy'⟩ := H.unbounded t (target t)
    have hm : max x y ∈ D := by
      rcases le_total x y with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    refine ⟨_,hm,hpx.trans (le_max_left _ _),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hy'.trans_le (H.mono _ hy hm (le_max_right _ _))
    · exact (h i hi).trans_le (H.mono _ hx hm (le_max_left _ _))

structure Heights (ι : Type) (M : Domain A B C) where
  mu : Scale ι I M.mu
  a : Scale ι A M.a
  b : Scale ι B M.b
  c : Scale ι C M.c

/-- Height inequalities for one new coding round. -/
structure Codes (H : Heights ι M) (ν : I) (bit : Bool)
    (prev l e : Triple A B C) : Prop where
  next : prev ≤ l
  start : ∀ t, H.mu.h t ν ≤ H.a.h t l.1
  sep : ∀ t, max (H.b.h t prev.2.1) (H.c.h t prev.2.2) < H.a.h t l.1
  y : ∀ t, H.a.h t e.1 < H.b.h t l.2.1
  z : ∀ t, H.a.h t e.1 < H.c.h t l.2.2
  order : ∀ t, if bit then H.c.h t e.2.2 < H.b.h t l.2.1 else H.b.h t e.2.1 < H.c.h t l.2.2

variable [Finite ι] {S : Strategy U} {ν : I} {s : Position A B C} {n : ℕ}

theorem Inside.start (J : Inside S M) (H : Heights ι M) :
    ∃ ν ∈ M.mu, (∀ n, Good (U.wins ν) initial n) ∧ ∀ t,
      H.a.h t S.first.1 < H.mu.h t ν ∧ H.b.h t S.first.2.1 < H.mu.h t ν ∧
      H.c.h t S.first.2.2 < H.mu.h t ν := by
  obtain ⟨i,hi⟩ := J.nonempty
  obtain ⟨j,hj,_,h⟩ := H.mu.high hi (fun t =>
    max (H.a.h t S.first.1) (max (H.b.h t S.first.2.1) (H.c.h t S.first.2.2)))
  refine ⟨S.pick j,J.pick j hj,S.win j,?_⟩
  intro t
  have ht := (h t).trans_le (H.mu.mono t hj (J.pick j hj) (S.high j).le)
  simpa only [max_lt_iff] using ht

/-- For bit one, fix the prospective c request first, then choose b above
the bound on all possible c endpoints as b varies. -/
theorem Inside.coding (J : Inside S M) (H : Heights ι M)
    (hν : ν ∈ M.mu) (hs : M.Built s) (hg : Good (U.wins ν) s (n+1))
    {prev : Triple A B C} (hp : M.Has prev) (bit : Bool) :
    ∃ l p e, M.Has l ∧ M.Has p ∧ M.Has e ∧ l ≤ p ∧ Below p e ∧
      Good (U.wins ν) (play s l p e) n ∧ Codes H ν bit prev l e := by
  obtain ⟨a,ha,ha',hta⟩ := H.a.high hp.1 (fun t =>
    max (H.mu.h t ν) (max (H.b.h t prev.2.1) (H.c.h t prev.2.2)))
  let x := (S.endpoint ν n s (a,S.origin.2)).1
  have pick : ∃ b ∈ M.b, ∃ c ∈ M.c, prev.2.1 ≤ b ∧ prev.2.2 ≤ c ∧
      (∀ t, H.a.h t x < H.b.h t b) ∧ (∀ t, H.a.h t x < H.c.h t c) ∧
      ∀ t, if bit then H.c.h t (S.endpoint ν n s (a,b,c)).2.2 < H.b.h t b
           else H.b.h t (S.endpoint ν n s (a,b,c)).2.1 < H.c.h t c := by
    cases bit with
    | false =>
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => H.a.h t x)
      let y := (S.endpoint ν n s (a,b,S.origin.2.2)).2.1
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => max (H.a.h t x) (H.b.h t y))
      refine ⟨b,hb,c,hc,hb',hc',htb,fun t => (max_lt_iff.mp (htc t)).1,?_⟩
      intro t
      simp only [Bool.false_eq_true,ite_false,S.sameB ν n s a b c]
      exact (max_lt_iff.mp (htc t)).2
    | true =>
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => H.a.h t x)
      let z := S.boundB ν n s a c
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => max (H.a.h t x) (H.c.h t z))
      refine ⟨b,hb,c,hc,hb',hc',fun t => (max_lt_iff.mp (htb t)).1,htc,?_⟩
      intro t
      have he := (J.moves (n := n) (l := (a,b,c)) hν hs ⟨ha,hb,hc⟩).2.2.2
      exact (H.c.mono t he (J.bound hν hs ha hc) (S.boundThird ν n s a b c)).trans_lt
        ((max_lt_iff.mp (htb t)).2)
  obtain ⟨b,hb,c,hc,hb',hc',h1,h2,h3⟩ := pick
  have hl : M.Has (a,b,c) := ⟨ha,hb,hc⟩
  obtain ⟨hh,hk⟩ := J.moves (n := n) hν hs hl
  obtain ⟨hle,hlt,hg'⟩ := S.respond _ _ _ (a,b,c) hg
  refine ⟨_,_,_,hl,hh,hk,hle,hlt,hg',⟨⟨ha',hb',hc'⟩,
    fun t => (max_lt_iff.mp (hta t)).1.le,fun t => (max_lt_iff.mp (hta t)).2,?_,?_,h3⟩⟩
  · intro t
    rw [S.sameA]
    exact h1 t
  · intro t
    rw [S.sameA]
    exact h2 t

end Moore.Game
