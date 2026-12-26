import PaperII.HighPathGuide

/-!
# A finite guard for every possible contribution to a dense reply

Use the transitive closure of all possible replies at the current
prefix. The last move is played above that countable closure. The
gap after the last endpoint then bounds the closure at each of the
three cuts, and all earlier intervals give the desired readings.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

theorem endpoint {k : O} (h : k ≤ c) {t : Track k.ToType} {l z e : k.ToType}
    (L : Log (up h ⁻¹' Y) t N) (b : ∀ x ∈ up h ⁻¹' X, x < l)
    (g : ∀ x ∈ up h ⁻¹' X, x ∉ (t.add l z e).gaps) : CutBound X Y k := by
  refine ⟨up h L.last,up_mem h L.lastIn,?_⟩
  intro x m
  obtain ⟨j,rfl⟩ := up_onto h m.2
  have v : j < L.last := lt_of_not_ge fun r => g j m.1
    (.inr ⟨_,L.eqLast,r,b j m.1⟩)
  exact ToType.mk.symm.strictMono (up_mono h v)

theorem windows (y : Shape Y) (cl : F.closes p Y) (l : p ≤ q)
    (hν : ν ∈ (K.dom Y).mu) (hs : (K.dom Y).Built s)
    {H : Heights ι (K.dom Y)} (L : Pattern H ν u s N)
    (win : Good (safe K F q ν) s 1) :
    let X := roof K F p ν s
    X ⊆ Y ∧ up K.mu.le ⁻¹' X = Iio ν ∧ CutBound X Y a ∧ CutBound X Y b ∧ CutBound X Y c ∧
    Windows (up K.a_le ⁻¹' X) N L.a.first L.a.lo L.a.hi ∧
    Windows (up K.b_le ⁻¹' X) N L.b.first L.b.lo L.b.hi ∧
    Windows (up (le_refl c) ⁻¹' X) N L.c.first L.c.lo L.c.hi := by
  let X := roof K F p ν s
  have sub : X ⊆ Y := fun _ j => j Y (K.pins_sub y.initial hν hs) cl
  have sm := y.small.mono sub
  obtain ⟨x,hx⟩ := count_bound K.sizes.a (sm.preimage (up_mono K.a_le).injective)
  obtain ⟨v,hv⟩ := count_bound K.sizes.largeB (sm.preimage (up_mono K.b_le).injective)
  obtain ⟨w,hw⟩ := count_bound K.sizes.largeC (sm.preimage (up_mono (le_refl c)).injective)
  obtain ⟨x',e,_,_,r⟩ := win x
  obtain ⟨v',d,_,_,o⟩ := r v
  obtain ⟨w',g,_,_,h⟩ := o w
  change safe K F q ν (play s (x,v,w) (x',v',w') (e,d,g)) at h
  have inc : X ⊆ roof K F q ν (play s (x,v,w) (x',v',w') (e,d,g)) :=
    F.span_mono l (K.pins_mono le_rfl (subset_insert _ _) (subset_insert _ _)
      (subset_insert _ _))
  have pins := F.le_span p (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)
  have ga (j) (m : j ∈ up K.a_le ⁻¹' X) := h.2.1 j (inc m)
  have gb (j) (m : j ∈ up K.b_le ⁻¹' X) := h.2.2.1 j (inc m)
  have gc (j) (m : j ∈ up (le_refl c) ⁻¹' X) := h.2.2.2 j (inc m)
  exact ⟨sub,Subset.antisymm ((preimage_mono inc).trans h.1)
    (fun _ j => pins (.inl (mem_image_of_mem _ j))),endpoint _ L.a hx ga,
    endpoint _ L.b hv gb,endpoint _ L.c hw gc,
    L.a.windows (p := x') (e := e) (fun _ j => pins (.inr (.inl (.inl (mem_image_of_mem _ j)))))
      hx ga,
    L.b.windows (p := v') (e := d) (fun _ j => pins (.inr (.inl (.inr (mem_image_of_mem _ j)))))
      hv gb,
    L.c.windows (p := w') (e := g) (fun _ j => pins (.inr (.inr (mem_image_of_mem _ j)))) hw gc⟩

abbrev guideAt (K : Cuts a b c) (F : Field P c.ToType) :=
  Guide fun r : P × I => safe K F r.1 r.2

def Tall {H : Heights ι (K.dom Y)} (S : guideAt K F) (ν : I) (w : Control H) [Nonempty ι] :=
  ∀ t, w.grid.a.h t S.first.1 < w.grid.mu.h t ν ∧
    w.grid.b.h t S.first.2.1 < w.grid.mu.h t ν ∧ w.grid.c.h t S.first.2.2 < w.grid.mu.h t ν

theorem canopy [Nonempty ι] {D : ι → LadderTable} (d : Family D a b Y)
    (y : Shape Y) (cl : F.closes p Y) (l : p ≤ q)
    {S : guideAt K F} (J : InternalGuide S (q,ν) (K.dom Y))
    (hν : ν ∈ (K.dom Y).mu) (win : ∀ n, Good (safe K F q ν) initial n)
    (cut : Tall S ν (d.control K y.initial)) (u : ℕ → Bool) :
    ∃ X, Ahead a b X Y ∧ ∃ g : Finset c.ToType, ↑g ⊆ X ∧ F.see g p ⊆ X ∧
      ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ X → ∀ t, Pass (D t) a b K.mu Z Y u := by
  let H := K.scales y.initial d.ladders
  let w : Control H := d.control K y.initial
  obtain ⟨N,hN⟩ := w.mu.bounded ν hν
  obtain ⟨s,hs,hg,⟨B⟩⟩ := J.pattern w.grid u win cut N 1
  let L := w.transfer B hν
  let X := roof K F p ν s
  obtain ⟨sub,hm,b1,b2,b3,wa,wb,wc⟩ := windows y cl l hν hs L hg
  obtain ⟨hx,he⟩ := mu_eq K.mu.le (X := X) hm
  have hlt : otp X ω₁ < otp Y ω₁ := by
    have hv := (y.initial.2 _ (up_mem K.mu.le hν).2).mp hν
    rw [up_val] at hv
    exact he.trans_lt hv
  have ok (i : ι) : PairOK (D i) a b X Y :=
    ⟨hx,y.initial,hlt,d.mu.good i,b1,b2,b3,d.a.good i,d.b.good i,d.c.good i⟩
  obtain ⟨G,fin,ins,res⟩ := d.guards K.mu ok
  let g := fin.toFinset
  have inside : (g : Set c.ToType) ⊆ X := fin.coe_toFinset.symm ▸ ins
  have ia : up K.a_le ⁻¹' X ⊆ (K.dom Y).a := preimage_mono sub
  have ib : up K.b_le ⁻¹' X ⊆ (K.dom Y).b := preimage_mono sub
  have ic : up (le_refl c) ⁻¹' X ⊆ (K.dom Y).c := preimage_mono sub
  have hp : ∀ t k, k < H.mu.h t ν →
      Scan.read (post (up K.a_le ⁻¹' X) (H.a.h t) (H.mu.h t ν))
        (post (up K.b_le ⁻¹' X) (H.b.h t) (H.mu.h t ν))
        (post (up (le_refl c) ⁻¹' X) (H.c.h t) (H.mu.h t ν))
        k = some (u k) := by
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
  refine ⟨X,⟨sub,hlt,b1,b2,b3⟩,g,inside,F.span_closed _ _ g inside,?_⟩
  intro Z z m bz t
  apply (res Z z (fin.coe_toFinset ▸ m) bz t u).mpr
  intro k hk
  change k < height (D t (otp Y ω₁)) (otp X ω₁) at hk
  rw [he] at hk
  let n := height (D t (otp Y ω₁)) (otp X ω₁)
  change Scan.read (imageHeights (D t) X Y a n) (imageHeights (D t) X Y b n)
    (imageHeights (D t) X Y c n) k = some (u k)
  rw [← image_eq K.a_le,← image_eq K.b_le,← image_eq (le_refl c)]
  unfold n
  rw [he]
  exact hp t k hk

theorem guard [Nonempty ι] {D : ι → LadderTable} (d : Family D a b Y)
    (y : Shape Y) (cl : F.closes p Y) (l : p ≤ q)
    {S : guideAt K F} (J : InternalGuide S (q,ν) (K.dom Y))
    (hν : ν ∈ (K.dom Y).mu) (win : ∀ n, Good (safe K F q ν) initial n)
    (cut : Tall S ν (d.control K y.initial)) (u : ℕ → Bool) :
    ∃ g : Finset c.ToType, ↑g ⊆ Y ∧
      ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ F.see g p → ∀ t, Pass (D t) a b K.mu Z Y u := by
  obtain ⟨_,h,g,i,b,w⟩ := canopy d y cl l J hν win cut u
  exact ⟨g,i.trans h.sub,fun Z z v e => w Z z v (e.trans b)⟩

end NamedGame

end
end PaperII.HighPath
