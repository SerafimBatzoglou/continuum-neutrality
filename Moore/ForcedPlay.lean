import Moore.ForcedLimits

/-!
The scales may be chosen after meeting the countable requirements
for internal replies. No scale occurs in those requirements.
-/
namespace Moore.Game.Forced
open Reading Set
noncomputable section
variable {A B C ι : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {M : Domain A B C} {L : Limits A B C}
  {live : I → ℕ → Position A B C → Prop}

structure Inside (L : Limits A B C) (M : Domain A B C)
    (live : I → ℕ → Position A B C → Prop) : Prop where
  seed : M.mu.Nonempty
  origin : ∃ l, M.Has l
  cap : ∀ {s}, M.Built s → ∀ l, M.Has l → M.Has (L.bound s l)
  start : ∀ i ∈ M.mu, ∃ ν ∈ M.mu, i < ν ∧ ∀ n, live ν n initial
  step : ∀ {ν n s}, ν ∈ M.mu → M.Built s → live ν (n+1) s →
    ∀ l, M.Has l → ∃ p e, M.Has p ∧ M.Has e ∧ l ≤ p ∧ Below p e ∧
      e ≤ L.bound s l ∧ live ν n (play s l p e)

variable [Finite ι] {ν : I} {s : Position A B C} {n : ℕ}

theorem Inside.coding (J : Inside L M live) (H : Heights ι M)
    (hν : ν ∈ M.mu) (hs : M.Built s) (hg : live ν (n+1) s)
    {prev : Triple A B C} (hp : M.Has prev) (bit : Bool) :
    ∃ l p e, M.Has l ∧ M.Has p ∧ M.Has e ∧ l ≤ p ∧ Below p e ∧
      live ν n (play s l p e) ∧ Codes H ν bit prev l e := by
  obtain ⟨a,ha,ha',hta⟩ := H.a.high hp.1 (fun t =>
    max (H.mu.h t ν) (max (H.b.h t prev.2.1) (H.c.h t prev.2.2)))
  have hx : L.a s a ∈ M.a := (J.cap hs (a,prev.2) ⟨ha,hp.2⟩).1
  have pick : ∃ b ∈ M.b, ∃ c ∈ M.c, prev.2.1 ≤ b ∧ prev.2.2 ≤ c ∧
      (∀ t, H.a.h t (L.a s a) < H.b.h t b) ∧ (∀ t, H.a.h t (L.a s a) < H.c.h t c) ∧
      ∀ t, if bit then H.c.h t (L.c s c) < H.b.h t b else H.b.h t (L.b s b) < H.c.h t c := by
    cases bit with
    | false =>
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => H.a.h t (L.a s a))
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => max (H.a.h t (L.a s a)) (H.b.h t (L.b s b)))
      exact ⟨b,hb,c,hc,hb',hc',htb,fun t => (max_lt_iff.mp (htc t)).1,
        fun t => by simpa using (max_lt_iff.mp (htc t)).2⟩
    | true =>
      obtain ⟨c,hc,hc',htc⟩ := H.c.high hp.2.2 (fun t => H.a.h t (L.a s a))
      obtain ⟨b,hb,hb',htb⟩ := H.b.high hp.2.1 (fun t => max (H.a.h t (L.a s a)) (H.c.h t (L.c s c)))
      exact ⟨b,hb,c,hc,hb',hc',fun t => (max_lt_iff.mp (htb t)).1,htc,
        fun t => by simpa using (max_lt_iff.mp (htb t)).2⟩
  obtain ⟨b,hb,c,hc,hb',hc',h1,h2,h3⟩ := pick
  have hl : M.Has (a,b,c) := ⟨ha,hb,hc⟩
  have inM := J.cap hs _ hl
  obtain ⟨p,e,mp,me,lp,pe,bd,k⟩ := J.step hν hs hg _ hl
  refine ⟨_,_,_,hl,mp,me,lp,pe,k,⟨⟨ha',hb',hc'⟩,
    fun t => (max_lt_iff.mp (hta t)).1.le,fun t => (max_lt_iff.mp (hta t)).2,
    fun t => (H.a.mono t me.1 hx bd.1).trans_lt (h1 t),
    fun t => (H.a.mono t me.1 hx bd.1).trans_lt (h2 t),?_⟩⟩
  intro t
  split
  · exact (H.c.mono t me.2.2 inM.2.2 bd.2.2).trans_lt (by simpa [*,Limits.bound] using h3 t)
  · exact (H.b.mono t me.2.1 inM.2.1 bd.2.1).trans_lt (by simpa [*,Limits.bound] using h3 t)

theorem Inside.pattern (J : Inside L M live) (H : Heights ι M) (u : ℕ → Bool) :
    ∃ ν ∈ M.mu, ∃ s, M.Built s ∧ live ν 1 s ∧ ∃ N, (∀ t, H.mu.h t ν ≤ N) ∧
      Nonempty (Pattern H ν u s N) := by
  obtain ⟨i,hi⟩ := J.seed
  obtain ⟨l,hl⟩ := J.origin
  let f := L.bound initial l
  have mf := J.cap .initial _ hl
  obtain ⟨j,hj,_,h⟩ := H.mu.high hi (fun t =>
    max (H.a.h t f.1) (max (H.b.h t f.2.1) (H.c.h t f.2.2)))
  obtain ⟨ν,hν,lt,win⟩ := J.start j hj
  have cut (t) : H.a.h t f.1 < H.mu.h t ν ∧ H.b.h t f.2.1 < H.mu.h t ν ∧
      H.c.h t f.2.2 < H.mu.h t ν := by
    simpa only [max_lt_iff] using (h t).trans_le (H.mu.mono t hj hν lt.le)
  have go (N n : ℕ) : ∃ s, M.Built s ∧ live ν n s ∧ Nonempty (Pattern H ν u s N) := by
    induction N generalizing n with
    | zero =>
      obtain ⟨p,e,mp,me,_,_,bd,k⟩ := J.step hν .initial (win (n+1)) _ hl
      refine ⟨_,.next .initial hl mp me,k,⟨⟨Log.init _ _ me.1,
        Log.init _ _ me.2.1,Log.init _ _ me.2.2,?_,fun _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩⟩⟩
      · intro t
        exact ⟨(H.a.mono t me.1 mf.1 bd.1).trans_lt (cut t).1,
          (H.b.mono t me.2.1 mf.2.1 bd.2.1).trans_lt (cut t).2.1,
          (H.c.mono t me.2.2 mf.2.2 bd.2.2).trans_lt (cut t).2.2⟩
      · intro t
        constructor <;> intro i hi <;> exact (Nat.not_lt_zero _ hi).elim
    | succ N ih =>
      obtain ⟨s,hs,hg,⟨T⟩⟩ := ih (n+1)
      have hp : M.Has (T.a.last,T.b.last,T.c.last) := ⟨T.a.lastIn,T.b.lastIn,T.c.lastIn⟩
      obtain ⟨l,p,e,hl,hp',he,hle,hlt,hw,d⟩ := J.coding H hν hs hg hp (u N)
      exact ⟨_,.next hs hl hp' he,hw,⟨T.append hl he hle hlt d⟩⟩
  obtain ⟨N,hN⟩ := (finite_range (fun t => H.mu.h t ν)).bddAbove
  obtain ⟨s,hs,hg,hp⟩ := go N 1
  exact ⟨ν,hν,s,hs,hg,N,fun t => hN ⟨t,rfl⟩,hp⟩

end
end Moore.Game.Forced
