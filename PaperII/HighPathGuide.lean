import PaperII.HighPathField

/-!
# Responses with a fixed winning prefix

This is the finite response and pattern argument of Moore.Strategy
and Moore.Play with a different index type. The parameter includes
both the winning prefix and the countable ordinal. The first endpoints
are bounded uniformly in both parameters, before either is fixed.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame

variable {A B C R : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]

structure Guide (w : R → Position A B C → Prop) where
  origin : Triple A B C
  point : R → ℕ → Position A B C → Triple A B C → Triple A B C
  endpoint : R → ℕ → Position A B C → Triple A B C → Triple A B C
  respond : ∀ ν n s l, Good (w ν) s (n+1) →
    l ≤ point ν n s l ∧ Below (point ν n s l) (endpoint ν n s l) ∧
      Good (w ν) (play s l (point ν n s l) (endpoint ν n s l)) n
  first : Triple A B C
  boundFirst : ∀ ν n, endpoint ν n initial origin ≤ first
  boundB : R → ℕ → Position A B C → A → C → C
  boundThird : ∀ ν n s a b c, (endpoint ν n s (a,b,c)).2.2 ≤ boundB ν n s a c
  sameA : ∀ ν n s a b c,
    (endpoint ν n s (a,b,c)).1 = (endpoint ν n s (a,origin.2)).1
  sameB : ∀ ν n s a b c,
    (endpoint ν n s (a,b,c)).2.1 = (endpoint ν n s (a,b,origin.2.2)).2.1

theorem guide (w : R → Position A B C → Prop) (K : Sizes A B C) (size : #R < Order.cof A)
    [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C] :
    Nonempty (Guide w) := by
  classical
  let _ := large_nonempty K.a
  let _ := large_nonempty K.largeB
  let _ := large_nonempty K.largeC
  let origin : Triple A B C := (Classical.arbitrary _,Classical.arbitrary _,Classical.arbitrary _)
  have h (ν : R) (n : ℕ) (s : Position A B C) (a : A) :
      ∃ p e, Good (w ν) s (n+1) → a ≤ p ∧ p < e ∧
        ∀ b, ∃ q f, b ≤ q ∧ q < f ∧
        ∀ c, ∃ r g, c ≤ r ∧ r < g ∧
          Good (w ν) (play s (a,b,c) (p,q,r) (e,f,g)) n := by
    by_cases hg : Good (w ν) s (n+1)
    · obtain ⟨p,e,hs⟩ := hg a
      exact ⟨p,e,fun _ => hs⟩
    · exact ⟨a,a,fun h => (hg h).elim⟩
  choose p e ha using h
  have h' (ν : R) (n : ℕ) (s : Position A B C) (a : A) (b : B) :
      ∃ q f, Good (w ν) s (n+1) → b ≤ q ∧ q < f ∧
        ∀ c, ∃ r g, c ≤ r ∧ r < g ∧
          Good (w ν) (play s (a,b,c) (p ν n s a,q,r) (e ν n s a,f,g)) n := by
    by_cases hg : Good (w ν) s (n+1)
    · obtain ⟨q,f,hs⟩ := (ha ν n s a hg).2.2 b
      exact ⟨q,f,fun _ => hs⟩
    · exact ⟨b,b,fun h => (hg h).elim⟩
  choose q f hb using h'
  have h'' (ν : R) (n : ℕ) (s : Position A B C) (a : A) (b : B) (c : C) :
      ∃ r g, Good (w ν) s (n+1) → c ≤ r ∧ r < g ∧
        Good (w ν) (play s (a,b,c)
          (p ν n s a,q ν n s a b,r) (e ν n s a,f ν n s a b,g)) n := by
    by_cases hg : Good (w ν) s (n+1)
    · obtain ⟨r,g,hs⟩ := (hb ν n s a b hg).2.2 c
      exact ⟨r,g,fun _ => hs⟩
    · exact ⟨c,c,fun h => (hg h).elim⟩
  choose r g hc using h''
  choose ub hub using fun ν n s a c => strict_bound K.c (fun b => g ν n s a b c)
  have n : #(R × ℕ) < Order.cof A := by
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact mul_lt_of_lt (aleph0_lt_aleph_one.trans K.a).le size (aleph0_lt_aleph_one.trans K.a)
  have m := n.trans_le ((cof_bound _).trans K.b.le)
  have l := m.trans_le ((cof_bound _).trans K.c.le)
  obtain ⟨x,hx⟩ := strict_bound n (fun i => e i.1 i.2 initial origin.1)
  obtain ⟨y,hy⟩ := strict_bound m
    (fun i => f i.1 i.2 initial origin.1 origin.2.1)
  obtain ⟨z,hz⟩ := strict_bound l
    (fun i => g i.1 i.2 initial origin.1 origin.2.1 origin.2.2)
  refine ⟨⟨origin,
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

structure InternalGuide {w : R → Position A B C → Prop}
    (S : Guide w) (r : R) (M : Domain A B C) : Prop where
  origin : M.Has S.origin
  first : M.Has S.first
  moves : ∀ {n s l}, M.Built s → M.Has l →
    M.Has (S.point r n s l) ∧ M.Has (S.endpoint r n s l)
  bound : ∀ {n s a c}, M.Built s → a ∈ M.a → c ∈ M.c →
    S.boundB r n s a c ∈ M.c

variable {ι : Type} {M : Domain A B C} {w : R → Position A B C → Prop}
    {r : R} {S : Guide w} {ν : I} {n : ℕ} {s : Position A B C}

theorem InternalGuide.coding [Finite ι] (J : InternalGuide S r M) (H : Heights ι M)
    (hs : M.Built s) (hg : Good (w r) s (n+1))
    {prev : Triple A B C} (hp : M.Has prev) (bit : Bool) :
    ∃ l p e, M.Has l ∧ M.Has p ∧ M.Has e ∧ l ≤ p ∧ Below p e ∧
      Good (w r) (play s l p e) n ∧ Codes H ν bit prev l e := by
  obtain ⟨a,ha,ha',hta⟩ := H.a.high hp.1 (fun t =>
    max (H.mu.h t ν) (max (H.b.h t prev.2.1) (H.c.h t prev.2.2)))
  let x := (S.endpoint r n s (a,S.origin.2)).1
  have pick : ∃ b ∈ M.b, ∃ c ∈ M.c, prev.2.1 ≤ b ∧ prev.2.2 ≤ c ∧
      (∀ t, H.a.h t x < H.b.h t b) ∧ (∀ t, H.a.h t x < H.c.h t c) ∧
      ∀ t, if bit then H.c.h t (S.endpoint r n s (a,b,c)).2.2 < H.b.h t b
           else H.b.h t (S.endpoint r n s (a,b,c)).2.1 < H.c.h t c := by
    cases bit with
    | false =>
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => H.a.h t x)
      let y := (S.endpoint r n s (a,b,S.origin.2.2)).2.1
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => max (H.a.h t x) (H.b.h t y))
      refine ⟨b,hb,c,hc,hb',hc',htb,fun t => (max_lt_iff.mp (htc t)).1,?_⟩
      intro t
      simp only [Bool.false_eq_true,ite_false,S.sameB r n s a b c]
      exact (max_lt_iff.mp (htc t)).2
    | true =>
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => H.a.h t x)
      let z := S.boundB r n s a c
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => max (H.a.h t x) (H.c.h t z))
      refine ⟨b,hb,c,hc,hb',hc',fun t => (max_lt_iff.mp (htb t)).1,htc,?_⟩
      intro t
      have he := (J.moves (n := n) (l := (a,b,c)) hs ⟨ha,hb,hc⟩).2.2.2
      exact (H.c.mono t he (J.bound hs ha hc) (S.boundThird r n s a b c)).trans_lt
        ((max_lt_iff.mp (htb t)).2)
  obtain ⟨b,hb,c,hc,hb',hc',h1,h2,h3⟩ := pick
  have hl : M.Has (a,b,c) := ⟨ha,hb,hc⟩
  obtain ⟨hh,hk⟩ := J.moves (n := n) hs hl
  obtain ⟨hle,hlt,hg'⟩ := S.respond r _ _ (a,b,c) hg
  refine ⟨_,_,_,hl,hh,hk,hle,hlt,hg',⟨⟨ha',hb',hc'⟩,
    fun t => (max_lt_iff.mp (hta t)).1.le,fun t => (max_lt_iff.mp (hta t)).2,?_,?_,h3⟩⟩
  · intro t
    rw [S.sameA]
    exact h1 t
  · intro t
    rw [S.sameA]
    exact h2 t

theorem InternalGuide.pattern [Finite ι] (J : InternalGuide S r M) (H : Heights ι M) (u : ℕ → Bool)
    (win : ∀ n, Good (w r) initial n)
    (cut : ∀ t, H.a.h t S.first.1 < H.mu.h t ν ∧ H.b.h t S.first.2.1 < H.mu.h t ν ∧
      H.c.h t S.first.2.2 < H.mu.h t ν) (N n : ℕ) :
    ∃ s, M.Built s ∧ Good (w r) s n ∧ Nonempty (Pattern H ν u s N) := by
  induction N generalizing n with
  | zero =>
    obtain ⟨h1,h2⟩ := J.moves (n := n) .initial J.origin
    obtain ⟨_,_,hw⟩ := S.respond r _ _ S.origin (win (n+1))
    refine ⟨_,.next .initial J.origin h1 h2,hw,⟨⟨Log.init _ _ h2.1,
      Log.init _ _ h2.2.1,Log.init _ _ h2.2.2,?_,fun _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩⟩⟩
    · intro t
      have hb := S.boundFirst r n
      exact ⟨(H.a.mono t h2.1 J.first.1 hb.1).trans_lt (cut t).1,
        (H.b.mono t h2.2.1 J.first.2.1 hb.2.1).trans_lt (cut t).2.1,
        (H.c.mono t h2.2.2 J.first.2.2 hb.2.2).trans_lt (cut t).2.2⟩
    · intro t
      constructor <;> intro i hi <;> exact (Nat.not_lt_zero _ hi).elim
  | succ N ih =>
    obtain ⟨s,hs,hg,⟨L⟩⟩ := ih (n+1)
    have hp : M.Has (L.a.last,L.b.last,L.c.last) := ⟨L.a.lastIn,L.b.lastIn,L.c.lastIn⟩
    obtain ⟨l,p,e,hl,hp',he,hle,hlt,hw,d⟩ := J.coding H hs hg hp (u N)
    exact ⟨_,.next hs hl hp' he,hw,⟨L.append hl he hle hlt d⟩⟩

end NamedGame

end
end PaperII.HighPath
