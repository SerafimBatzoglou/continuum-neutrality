import PaperII.CHFirstInput
import Moore.ForcedGuards
/-! # Reversing an arbitrarily long finite terminal block

All rounds of Moore's game give occupied gaps strictly beyond the
cutoff. Restoring the discarded initial intervals therefore leaves
their numbering from the right unchanged. The word specified in the
game can depend on the common length, which is known before play.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Ordinal Cardinal Set
open scoped Classical
noncomputable section

namespace Reverse
open Reading.Scan Reading.Check
variable {x y z : Set ℕ} {s m n N i k : ℕ} {r : Word}

def tail (x : Set ℕ) (n : ℕ) : Set ℕ := {i | n ≤ i ∧ i ∈ x}

theorem hit (h : n < s) : Hit (tail x n) (tail y n) s m ↔ Hit x y s m := by
  constructor
  · rintro ⟨l,a,b⟩
    exact ⟨l,a.2,fun i g k t => b i g k ⟨h.le.trans g,t⟩⟩
  rintro ⟨l,a,b⟩
  exact ⟨l,⟨h.le.trans l,a⟩,fun i g k t => b i g k t.2⟩

theorem occ (h : n < s) :
    Occupied (tail x n) (tail y n) (tail z n) s ↔ Occupied x y z s := by
  have a : s-1 ∈ tail x n ↔ s-1 ∈ x := and_iff_right (show n ≤ s-1 by omega)
  simp only [Occupied,hit h,a]

theorem first (h : n < s) :
    First (tail x n) (tail y n) s m ↔ First x y s m := by
  simp only [First,hit h]

def mirror (r : Word) (N : ℕ) : Word := fun j => r (N - 1 - j)

variable (R : Rounds (tail x n) (tail y n) (tail z n) N (mirror r N))

theorem high (h : i < N) : n < R.start i := by
  obtain ⟨l,w,_,u⟩ := R.xhit i h
  exact w.1.trans_lt (lt_of_not_ge fun b => (R.start_spec h).2.2.2 l b
    (u.trans ((R.yhit i h).choose_spec.2.1.le.trans (R.yhit i h).choose_spec.2.2)) w)

theorem number (h : i < N) (e : N = i+1+k) :
    ACode.Numbered x y z (R.start i) k (fun j => R.start (i+1+j)) := by
  refine ⟨?_,?_,?_⟩
  · intro j g
    have u : i+1+j < N := by omega
    exact ⟨R.increasing h u (by omega),(occ (high R u)).mp (R.occupied u)⟩
  · intro j l t v m
    exact Nat.add_left_cancel (R.start_inj (by omega) (by omega) m)
  intro p l t
  have o := (occ ((high R h).trans l)).mpr t
  obtain ⟨m,hm⟩ := o.2.1
  obtain ⟨j,g,rfl,_⟩ := R.identify o hm R.coverY
  have ij : i < j := by
    rcases lt_trichotomy i j with d|rfl|d
    · exact d
    · exact (lt_irrefl _ l).elim
    exact (l.not_ge (R.increasing g h d).le).elim
  exact ⟨j-(i+1),by omega,congrArg R.start (by omega)⟩

include R in
theorem realize (hk : k < N) : ∃ f, ACode.RevBit x y z k (r k) f := by
  let j := N-1-k
  have hj : j < N := by omega
  have h := R.occupied hj
  have l := R.realize hj
  have b := read_at h
  rw [R.prior_card hj,l] at b
  have m := high R hj
  refine ⟨_,R.start j,Nat.find h.2.1,Nat.find h.2.2,((occ m).mp h).1,
    (first m).mp ((Nat.find_eq_iff h.2.1).mp rfl),
    (first m).mp ((Nat.find_eq_iff h.2.2).mp rfl),number R hj (by omega),?_⟩
  have eq : mirror r N j = r k := congrArg r (by omega : N-1-j = k)
  rw [← eq,Option.some.inj b,decide_eq_true_eq]

end Reverse

namespace Reverse
open Moore.Game.Forced

section
variable {A B C ι : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {M : Domain A B C} {L : Limits A B C}
  {live : I → ℕ → Position A B C → Prop} [Finite ι]

theorem pattern (J : Forced.Inside L M live) (H : Heights ι M) (target : Word) :
    ∃ ν ∈ M.mu, ∃ s, M.Built s ∧ live ν 1 s ∧ ∃ N, (∀ t, H.mu.h t ν ≤ N) ∧
      Nonempty (Pattern H ν (mirror target N) s N) := by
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
  have go (u : Word) (N n : ℕ) : ∃ s, M.Built s ∧ live ν n s ∧ Nonempty (Pattern H ν u s N) := by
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
  obtain ⟨s,hs,hg,hp⟩ := go (mirror target N) N 1
  exact ⟨ν,hν,s,hs,hg,N,fun t => hN ⟨t,rfl⟩,hp⟩

end

variable {Q ι : Type} [Preorder Q] [Finite ι] {a b c : O} (K : Game.Cuts a b c)
  {Y : Set c.ToType} {ν : I} {D : ι → LadderTable}

theorem tail_eq (C : LadderTable) (X Y : Set c.ToType) (k : O) (n : ℕ) :
    tail (imageHeights C X Y k 0) n = imageHeights C X Y k n := by
  ext
  simp only [tail,imageHeights,mem_ofPred_eq,Nat.zero_le,true_and]

variable {s : State a b c} {N : ℕ} {u : ℕ → Bool}

omit [Finite ι] in
theorem readout (hy : InitialMu Y) (hl : Cuts.Ladders a b Y D)
    (L : Pattern (K.scales hy hl) ν (mirror u N) s N)
    (hN : ∀ t, (K.scales hy hl).mu.h t ν ≤ N)
    {X : Set c.ToType} (xy : X ⊆ Y)
    (he : ∀ t, height (D t (otp Y ω₁)) (otp X ω₁) = height (D t (otp Y ω₁)) ν.toOrd.val)
    (wa : Windows (up K.a_le ⁻¹' X) N L.a.first L.a.lo L.a.hi)
    (wb : Windows (up K.b_le ⁻¹' X) N L.b.first L.b.lo L.b.hi)
    (wc : Windows (up (le_refl c) ⁻¹' X) N L.c.first L.c.lo L.c.hi) :
    ∀ t, ACode.Pass (D t) a b X Y u := by
  let H := K.scales hy hl
  have ia : up K.a_le ⁻¹' X ⊆ (K.dom Y).a := preimage_mono xy
  have ib : up K.b_le ⁻¹' X ⊆ (K.dom Y).b := preimage_mono xy
  have ic : up (le_refl c) ⁻¹' X ⊆ (K.dom Y).c := preimage_mono xy
  intro t k hk
  rw [he] at hk
  refine realize (n := height (D t (otp Y ω₁)) ν.toOrd.val) ?_ (hk.trans_le (hN t))
  rw [tail_eq,tail_eq,tail_eq,← image_eq K.a_le,← image_eq K.b_le,← image_eq (le_refl c)]
  obtain ⟨a,b,c⟩ := L.cut t
  have sa := wa.segments ia (H.a.mono t) L.a.firstIn L.a.loIn L.a.hiIn a (L.start t)
  have hi' (i : ℕ) (hi : i < N) : H.mu.h t ν ≤ H.a.h t (L.a.hi i) := by
    obtain ⟨p,_,hl,hh⟩ := L.a.hit i hi
    exact (L.start t i hi).trans
      (H.a.mono t (L.a.loIn i hi) (L.a.hiIn i hi) (hl.trans hh.le))
  have sb := wb.segments ib (H.b.mono t) L.b.firstIn L.b.loIn L.b.hiIn b
    (fun i hi => (hi' i hi).trans ((L.sep t).y i hi).le)
  have sc := wc.segments ic (H.c.mono t) L.c.firstIn L.c.loIn L.c.hiIn c
    (fun i hi => (hi' i hi).trans ((L.sep t).z i hi).le)
  exact (L.sep t).toRounds sa sb sc


variable (R : Requests Q c.ToType)

theorem guards (hy : InitialMu Y) (hl : Cuts.Ladders a b Y D)
    {live : I → ℕ → State a b c → Prop} {B : Limits a.ToType b.ToType c.ToType}
    (J : Forced.Inside B (K.dom Y) live) {G : Set Q} {l : Points a b c}
    (hi : Above K Y l)
    (finish : ∀ ν ∈ (K.dom Y).mu, ∀ s, (K.dom Y).Built s → live ν 1 s →
      ∃ q ∈ G, ∃ p e, pay K R ν (play s l p e) q)
    (target : ℕ → Bool) :
    ∃ q ∈ G, ∃ t : Finset c.ToType, ↑t ⊆ Y ∧
      ∀ r ≤ q, ∀ X, InitialMu X → X ⊆ Y → ↑t ⊆ X → X ⊆ R r t →
        ∀ j, ACode.Pass (D j) a b X Y target := by
  obtain ⟨ν,hν,s,hs,w,N,hN,⟨T⟩⟩ := pattern J (K.scales hy hl) target
  obtain ⟨q,hq,p,e,ok⟩ := finish ν hν s hs w
  obtain ⟨g,fin,sub,hit⟩ := mu_guard K hy hl hν
  let f := up K.a_le '' s.1.pts ∪ up K.b_le '' s.2.1.pts ∪ up (le_refl c) '' s.2.2.pts
  have hf : f.Finite := (((hs.finite.1.image _).union (hs.finite.2.1.image _)).union
    (hs.finite.2.2.image _))
  let t := (fin.union hf).toFinset
  have et : (↑t : Set c.ToType) = g ∪ f := Set.Finite.coe_toFinset _
  have ts : ↑t ⊆ seeds K ν s := by rw [et]; exact union_subset_union sub Subset.rfl
  have ts' : ↑t ⊆ seeds K ν (play s l p e) :=
    ts.trans (K.pins_mono (le_refl ν) (subset_insert _ _) (subset_insert _ _) (subset_insert _ _))
  refine ⟨q,hq,t,ts.trans (K.pins_sub hy hν hs),?_⟩
  intro r rq X hx xy tx xr
  have inside : X ⊆ pool K R ν (play s l p e) q :=
    fun _ h => ⟨r,rq,t,ts',xr h⟩
  rw [et,union_subset_iff] at tx
  have cut := hit X hx tx.1 ((preimage_mono inside).trans ok.1)
  apply readout K hy hl T hN xy cut
  · exact T.a.windows (p := p.1) (e := e.1)
      (fun _ m => tx.2 (Or.inl (Or.inl (mem_image_of_mem _ m))))
      (fun x m => hi.1 x (xy m)) (fun x m => ok.2.1 x (inside m))
  · exact T.b.windows (p := p.2.1) (e := e.2.1)
      (fun _ m => tx.2 (Or.inl (Or.inr (mem_image_of_mem _ m))))
      (fun x m => hi.2.1 x (xy m)) (fun x m => ok.2.2.1 x (inside m))
  · exact T.c.windows (p := p.2.2) (e := e.2.2)
      (fun _ m => tx.2 (Or.inr (mem_image_of_mem _ m)))
      (fun x m => hi.2.2 x (xy m)) (fun x m => ok.2.2.2 x (inside m))

end Reverse
end
end PaperII.CHFirst
