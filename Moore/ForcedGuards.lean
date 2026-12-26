import Moore.ForcedPlay

/-!
# Finite guards for all selected answers below a strengthening

Retain only the chosen points and finitely many entries on the first
cut. Every actual lower node containing these guards and occurring in
the allowed answers has the required reading, even if further choices
add new projection heights.
-/
namespace Moore.Game.Forced
open Reading Set Ordinal
noncomputable section
variable {Q ι : Type} [Preorder Q] [Finite ι] {a b c : O} (K : Cuts a b c)
  {Y : Set c.ToType} {ν : I} {D : ι → LadderTable}

theorem mu_guard (hy : InitialMu Y) (hl : Cuts.Ladders a b Y D)
    (hν : ν ∈ (K.dom Y).mu) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ up K.mu.le '' Iio ν ∧
      ∀ X, InitialMu X → g ⊆ X → (K.dom X).mu ⊆ Iio ν →
        ∀ t, height (D t (otp Y ω₁)) (otp X ω₁) = height (D t (otp Y ω₁)) ν.toOrd.val := by
  let Z := up K.mu.le '' Iio ν
  have eq : up K.mu.le ⁻¹' Z = Iio ν :=
    preimage_image_eq _ (up_mono K.mu.le).injective
  obtain ⟨hz,ez⟩ := mu_eq K.mu.le eq
  have lt := (hy.2 _ (up_mem K.mu.le hν).2).mp hν
  rw [up_val] at lt
  choose g fin sub hit using fun t => guard_mu K.mu hz hy (ez.trans_lt lt) (hl.mu t)
  refine ⟨⋃ t, g t,finite_iUnion fin,iUnion_subset sub,?_⟩
  intro X hx gx small t
  have all : proj X ω₁ ⊆ Z := by
    intro x m
    obtain ⟨y,rfl⟩ := up_onto K.mu.le m.2
    exact ⟨y,small m.1,rfl⟩
  have e : otp (proj X ω₁) ω₁ = otp X ω₁ :=
    congrArg (fun s : Set c.ToType => typeLT s)
      (show proj (proj X ω₁) ω₁ = proj X ω₁ by ext; simp [proj])
  have ini : InitialMu (proj X ω₁) := by
    unfold InitialMu
    rw [e]
    exact ⟨hx.1,fun x h => by simpa [proj,h] using hx.2 x h⟩
  rw [← e,← ez]
  apply hit t _ ini _ all
  intro x m
  obtain ⟨y,_,ey⟩ := sub t m
  exact ⟨gx (mem_iUnion.mpr ⟨t,m⟩),by rw [← ey,up_val]; exact y.toOrd.property⟩

variable {s : State a b c} {N : ℕ} {u : ℕ → Bool}

omit [Finite ι] in
theorem readout (hy : InitialMu Y) (hl : Cuts.Ladders a b Y D)
    (L : Pattern (K.scales hy hl) ν u s N)
    (hN : ∀ t, (K.scales hy hl).mu.h t ν ≤ N)
    {X : Set c.ToType} (xy : X ⊆ Y)
    (he : ∀ t, height (D t (otp Y ω₁)) (otp X ω₁) = height (D t (otp Y ω₁)) ν.toOrd.val)
    (wa : Windows (up K.a_le ⁻¹' X) N L.a.first L.a.lo L.a.hi)
    (wb : Windows (up K.b_le ⁻¹' X) N L.b.first L.b.lo L.b.hi)
    (wc : Windows (up (le_refl c) ⁻¹' X) N L.c.first L.c.lo L.c.hi) :
    ∀ t, Pass (D t) a b K.mu X Y u := by
  let H := K.scales hy hl
  have ia : up K.a_le ⁻¹' X ⊆ (K.dom Y).a := preimage_mono xy
  have ib : up K.b_le ⁻¹' X ⊆ (K.dom Y).b := preimage_mono xy
  have ic : up (le_refl c) ⁻¹' X ⊆ (K.dom Y).c := preimage_mono xy
  intro t k hk
  rw [he] at hk
  change Scan.read (imageHeights (D t) X Y a (height (D t (otp Y ω₁)) (otp X ω₁)))
    (imageHeights (D t) X Y b (height (D t (otp Y ω₁)) (otp X ω₁)))
    (imageHeights (D t) X Y c (height (D t (otp Y ω₁)) (otp X ω₁))) k = some (u k)
  rw [he,← image_eq K.a_le,← image_eq K.b_le,← image_eq (le_refl c)]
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
  exact ((L.sep t).toRounds sa sb sc).realize (hk.trans_le (hN t))


variable (R : Requests Q c.ToType)

def Above (Y : Set c.ToType) (l : Points a b c) : Prop :=
  (∀ x ∈ (K.dom Y).a, x < l.1) ∧ (∀ y ∈ (K.dom Y).b, y < l.2.1) ∧
    (∀ z ∈ (K.dom Y).c, z < l.2.2)

theorem above (cnt : Y.Countable) : ∃ l, Above K Y l := by
  obtain ⟨x,hx⟩ := count_bound K.sizes.a (cnt.preimage (up_mono K.a_le).injective)
  obtain ⟨y,hy⟩ := count_bound K.sizes.largeB (cnt.preimage (up_mono K.b_le).injective)
  obtain ⟨z,hz⟩ := count_bound K.sizes.largeC (cnt.preimage (up_mono (le_refl c)).injective)
  exact ⟨(x,y,z),hx,hy,hz⟩

theorem guards (hy : InitialMu Y) (hl : Cuts.Ladders a b Y D)
    {live : I → ℕ → State a b c → Prop} {B : Limits a.ToType b.ToType c.ToType}
    (J : Inside B (K.dom Y) live) {G : Set Q} {l : Points a b c}
    (hi : Above K Y l)
    (finish : ∀ ν ∈ (K.dom Y).mu, ∀ s, (K.dom Y).Built s → live ν 1 s →
      ∃ q ∈ G, ∃ p e, pay K R ν (play s l p e) q)
    (target : ℕ → Bool) :
    ∃ q ∈ G, ∃ t : Finset c.ToType, ↑t ⊆ Y ∧
      ∀ r ≤ q, ∀ X, InitialMu X → X ⊆ Y → ↑t ⊆ X → X ⊆ R r t →
        ∀ j, Pass (D j) a b K.mu X Y target := by
  obtain ⟨ν,hν,s,hs,w,N,hN,⟨T⟩⟩ := J.pattern (K.scales hy hl) target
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

end
end Moore.Game.Forced
