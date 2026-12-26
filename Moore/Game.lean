import Moore.Rounds
import Moore.Branches

/-!
# Finite games for simultaneous oscillations

A player asks for lower bounds on A, B, C successively. On each coordinate the
second player chooses a point above the request and an endpoint strictly above
the point. At the end every closure point in a projection must avoid all the
gaps from earlier endpoints to subsequent requests.

The finite horizon is arbitrary. This suffices since the first endpoints can be
bounded uniformly over all countable ordinals and all natural horizons. The
proof uses a diagonal family of responses in place of an infinite game.
-/

namespace Moore.Game

open Moore.Reading Ordinal Cardinal Set

/-- A statement holding on a club, witnessed by closure under one function. -/
def ClubFor (P : I → Prop) : Prop :=
  ∃ f : I → I, ∀ ν, Limit ν → (∀ ξ < ν, f ξ < ν) → P ν

namespace ClubFor

variable {P Q : I → Prop}

theorem mono (hp : ClubFor P) (h : ∀ ν, P ν → Q ν) : ClubFor Q := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f, fun ν hl hc => h ν (hf ν hl hc)⟩

theorem all (h : ∀ ν, P ν) : ClubFor P := ⟨id,fun ν _ _ => h ν⟩

theorem and (hp : ClubFor P) (hq : ClubFor Q) : ClubFor (fun ν => P ν ∧ Q ν) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨fun ξ => max (f ξ) (g ξ), fun ν hl hc =>
    ⟨hf ν hl (fun ξ h => lt_of_le_of_lt (le_max_left _ _) (hc ξ h)),
     hg ν hl (fun ξ h => lt_of_le_of_lt (le_max_right _ _) (hc ξ h))⟩⟩

theorem countable {ι : Type*} [Countable ι] {R : ι → I → Prop}
    (h : ∀ i, ClubFor (R i)) : ClubFor (fun ν => ∀ i, R i ν) := by
  unfold ClubFor at h
  choose f hf using h
  choose g hg using fun ξ => bound (countable_range fun i => f i ξ)
  refine ⟨g,fun ν hl hc i => hf i ν hl ?_⟩
  exact fun ξ hξ => (hg ξ _ ⟨i,rfl⟩).trans (hc ξ hξ)

theorem above (hp : ClubFor P) (i : I) : ∃ ν, i < ν ∧ P ν := by
  obtain ⟨f,hf⟩ := hp
  choose g hg using fun ξ => bound (s := {ξ,f ξ}) (by simp)
  obtain ⟨ν,hν,hc⟩ := Branches.closure_point g (countable_singleton i)
  refine ⟨ν,hν i (by simp),hf ν ⟨⟨i,hν i (by simp)⟩,?_⟩ ?_⟩
  · exact fun ξ hξ => ⟨g ξ,hg ξ ξ (by simp),hc ξ hξ⟩
  · exact fun ξ hξ => (hg ξ (f ξ) (by simp)).trans (hc ξ hξ)

end ClubFor

variable {A B C : Type}

/-- Properties of the closures of a *fixed* finite set as ν varies. -/
structure Small (T : I → Set A) : Prop where
  count : ∀ ξ, (T ξ).Countable
  cont : ∀ ν, Limit ν → ∀ x ∈ T ν, ∃ ξ < ν, x ∈ T ξ

theorem Small.below {T : I → Set I} (t : Small T) : ClubFor (fun ν => T ν ⊆ Iio ν) := by
  choose f hf using fun ξ => bound (t.count ξ)
  refine ⟨f,?_⟩
  intro ν hl hc x hx
  obtain ⟨ξ,hξ,h⟩ := t.cont ν hl x hx
  exact (hf ξ x h).trans (hc ξ hξ)

/-- When p is the supremum of an increasing sequence e indexed by ω₁,
closures of a fixed finite set at club many ν have no point in [e ν,p). -/
theorem Small.gap [LinearOrder A] {T : I → Set A} (t : Small T)
    {e : I → A} (he : StrictMono e) {p : A} (hp : IsLUB (range e) p) :
    ClubFor (fun ν => ∀ x ∈ T ν, x < p → x < e ν) := by
  classical
  have h : ∀ x : Iio p, ∃ i, x.val < e i := by
    intro x
    obtain ⟨_,⟨i,rfl⟩,hlt,-⟩ := hp.exists_between x.property
    exact ⟨i,hlt⟩
  choose idx hi using h
  have h' (ξ : I) : ∃ i, ∀ x ∈ T ξ, x < p → x < e i := by
    let U : Set (Iio p) := Subtype.val ⁻¹' T ξ
    have hu : U.Countable := (t.count ξ).preimage Subtype.val_injective
    obtain ⟨i,hi'⟩ := bound (hu.image idx)
    exact ⟨i,fun x hx hxp =>
      (hi ⟨x,hxp⟩).trans (he (hi' _ (mem_image_of_mem idx (show (⟨x,hxp⟩ : Iio p) ∈ U from hx))))⟩
  choose f hf using h'
  refine ⟨f,?_⟩
  intro ν hl hc x hx hxp
  obtain ⟨ξ,hξ,h⟩ := t.cont ν hl x hx
  exact (hf ξ x h hxp).trans (he (hc ξ hξ))

/-- The three projections of one game position store finite sets of chosen
points, the last endpoint if any, and the union of all previous gaps. -/
structure Track (A : Type) where
  pts : Set A
  last : Option A
  gaps : Set A

abbrev Position (A B C : Type) := Track A × Track B × Track C
abbrev Triple (A B C : Type) := A × B × C

namespace Track

def empty : Track A := ⟨∅,none,∅⟩

def add [LinearOrder A] (s : Track A) (l p e : A) : Track A where
  pts := insert p s.pts
  last := some e
  gaps := s.gaps ∪ {x | ∃ q, s.last = some q ∧ q ≤ x ∧ x < l}

def Weaker (s t : Track A) : Prop := s.pts = t.pts ∧ s.last = t.last ∧ s.gaps ⊆ t.gaps

theorem Weaker.add [LinearOrder A] {s t : Track A} (h : Weaker s t)
    {l l' : A} (hle : l ≤ l') (p e : A) : Weaker (s.add l p e) (t.add l' p e) := by
  refine ⟨congrArg (insert p) h.1,rfl,?_⟩
  rintro x (hx | ⟨q,hq,hx,hl⟩)
  · exact Or.inl (h.2.2 hx)
  · exact Or.inr ⟨q,h.2.1.symm.trans hq,hx,hl.trans_le hle⟩

end Track

def initial : Position A B C := (Track.empty,Track.empty,Track.empty)

variable [LinearOrder A] [LinearOrder B] [LinearOrder C]

def play (s : Position A B C) (l p e : Triple A B C) : Position A B C :=
  (s.1.add l.1 p.1 e.1, s.2.1.add l.2.1 p.2.1 e.2.1, s.2.2.add l.2.2 p.2.2 e.2.2)

def Weaker (s t : Position A B C) : Prop :=
  s.1.Weaker t.1 ∧ s.2.1.Weaker t.2.1 ∧ s.2.2.Weaker t.2.2

theorem Weaker.play {s t : Position A B C} (h : Weaker s t) {l l' : Triple A B C}
    (hl : l ≤ l') (p e : Triple A B C) : Weaker (play s l p e) (play t l' p e) :=
  ⟨h.1.add hl.1 _ _, h.2.1.add hl.2.1 _ _, h.2.2.add hl.2.2 _ _⟩

/-- The exact finite game, in the order of the three requests and replies. -/
def Good (P : Position A B C → Prop) (s : Position A B C) : ℕ → Prop
  | 0 => P s
  | n+1 => ∀ a, ∃ p e, a ≤ p ∧ p < e ∧
      ∀ b, ∃ q f, b ≤ q ∧ q < f ∧
      ∀ c, ∃ r g, c ≤ r ∧ r < g ∧ Good P (play s (a,b,c) (p,q,r) (e,f,g)) n

theorem Good.weaken {P : Position A B C → Prop}
    (h : ∀ s t, Weaker s t → P t → P s) {s t : Position A B C} (w : Weaker s t)
    {n : ℕ} (ht : Good P t n) : Good P s n := by
  induction n generalizing s t with
  | zero => exact h s t w ht
  | succ n ih =>
    intro a
    obtain ⟨p,e,ha,he,k⟩ := ht a
    refine ⟨p,e,ha,he,?_⟩
    intro b
    obtain ⟨q,f,hb,hf,k'⟩ := k b
    refine ⟨q,f,hb,hf,?_⟩
    intro c
    obtain ⟨r,g,hc,hg,k''⟩ := k' c
    exact ⟨r,g,hc,hg,ih (w.play (le_refl (a,b,c)) _ _) k''⟩

/-- Only the inequalities for the three cofinalities are used. -/
structure Sizes (A B C : Type) [LinearOrder A] [LinearOrder B] [LinearOrder C] : Prop where
  a : ℵ₁ < Order.cof A
  b : #A < Order.cof B
  c : #B < Order.cof C

theorem cof_bound (A : Type) [LinearOrder A] : Order.cof A ≤ #A :=
  (Order.cof_le (s := (univ : Set A)) (fun a => ⟨a,mem_univ _,le_rfl⟩)).trans
    (mk_subtype_le _)

theorem strict_bound {J : Type} (h : #J < Order.cof A) (f : J → A) :
    ∃ a, ∀ j, f j < a := by
  have hn : ¬IsCofinal (range f) := fun hc =>
    h.not_ge ((Order.cof_le hc).trans mk_range_le)
  obtain ⟨a,ha⟩ := not_isCofinal_iff.mp hn
  exact ⟨a,fun j => ha _ ⟨j,rfl⟩⟩

theorem Sizes.largeB (K : Sizes A B C) : ℵ₁ < Order.cof B :=
  (K.a.trans_le (cof_bound A)).trans K.b

theorem Sizes.largeC (K : Sizes A B C) : ℵ₁ < Order.cof C :=
  (K.largeB.trans_le (cof_bound B)).trans K.c

private theorem mulBound {D E : Type} {m : Cardinal.{0}} (hm : ℵ₀ ≤ m)
    (hd : #D ≤ m) (he : #E ≤ m) : #(D × E) ≤ m := by
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact mul_le_of_le hm hd he

theorem Sizes.second (K : Sizes A B C) : #(I × A × A) < Order.cof B := by
  have h := (K.a.trans_le (cof_bound A)).le
  have h' := aleph0_lt_aleph_one.le.trans h
  exact (mulBound h' (Branches.level_card.trans_le h) (mulBound h' le_rfl le_rfl)).trans_lt K.b

theorem Sizes.third (K : Sizes A B C) : #(I × A × A × B × B) < Order.cof C := by
  have h := (K.largeB.trans_le (cof_bound B)).le
  have ha := K.b.le.trans (cof_bound B)
  have h' := aleph0_lt_aleph_one.le.trans h
  exact (mulBound h' (Branches.level_card.trans_le h)
    (mulBound h' ha (mulBound h' ha (mulBound h' le_rfl le_rfl)))).trans_lt K.c

def Below (p e : Triple A B C) : Prop := p.1 < e.1 ∧ p.2.1 < e.2.1 ∧ p.2.2 < e.2.2

omit [LinearOrder A] in
private theorem critical [Nonempty A] (P : A → Prop) : ∃ a, P a → ∀ x, P x := by
  by_cases h : ∀ x, P x
  · exact ⟨Classical.arbitrary _,fun _ => h⟩
  · obtain ⟨a,ha⟩ := not_forall.mp h
    exact ⟨a,fun hp => (ha hp).elim⟩

/-- A lower request on each coordinate simultaneously dominates all the
critical requests across countable ordinals at a fixed horizon. The second
and third requests are uniform even in the earlier same-round responses. -/
theorem dominate (K : Sizes A B C) (P : I → Position A B C → Prop)
    (hp : ∀ ν s t, Weaker s t → P ν t → P ν s)
    (s : Position A B C) (n : ℕ) :
    ∃ l : Triple A B C, ∀ ν p e, l ≤ p → Below p e →
      Good (P ν) (play s l p e) n → Good (P ν) s (n+1) := by
  classical
  let _ : Nonempty A := mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans aleph0_lt_aleph_one).trans
    (K.a.trans_le (cof_bound A))).ne'
  let _ : Nonempty B := mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans aleph0_lt_aleph_one).trans
    (K.largeB.trans_le (cof_bound B))).ne'
  let _ : Nonempty C := mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans aleph0_lt_aleph_one).trans
    (K.largeC.trans_le (cof_bound C))).ne'
  let R (ν : I) (a p e : A) (b q f : B) (c : C) := ∃ r g, c ≤ r ∧ r < g ∧
    Good (P ν) (play s (a,b,c) (p,q,r) (e,f,g)) n
  let Q (ν : I) (a p e : A) (b : B) := ∃ q f, b ≤ q ∧ q < f ∧ ∀ c, R ν a p e b q f c
  let U (ν : I) (a : A) := ∃ p e, a ≤ p ∧ p < e ∧ ∀ b, Q ν a p e b
  choose a ha using fun ν => critical (U ν)
  choose b hb using fun ν p e => critical (Q ν (a ν) p e)
  choose c hc using fun ν p e q f => critical (R ν (a ν) p e (b ν p e) q f)
  obtain ⟨a',ha'⟩ := strict_bound (Branches.level_card.trans_lt K.a) a
  obtain ⟨b',hb'⟩ := strict_bound K.second (fun i => b i.1 i.2.1 i.2.2)
  obtain ⟨c',hc'⟩ := strict_bound K.third
    (fun i => c i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  refine ⟨(a',b',c'),?_⟩
  rintro ν ⟨p,q,r⟩ ⟨e,f,g⟩ hl hn hgood
  have sa := (ha' ν).le
  have sb : b ν p e ≤ b' := (hb' (ν,p,e)).le
  have sc : c ν p e q f ≤ c' := (hc' (ν,p,e,q,f)).le
  have w : Weaker s s := ⟨⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩⟩
  exact ha ν ⟨p,e,sa.trans hl.1,hn.1,hb ν p e ⟨q,f,sb.trans hl.2.1,hn.2.1,
    hc ν p e q f ⟨r,g,sc.trans hl.2.2,hn.2.2,
      hgood.weaken (hp ν) (w.play ⟨sa,sb,sc⟩ _ _)⟩⟩⟩

/-- Recursion along ω₁. Each coordinate of a new endpoint exceeds its
predecessors and all lower requests generated by the earlier endpoints. -/
theorem endpoints (K : Sizes A B C) (p : Triple A B C)
    (f : I → Triple A B C → Triple A B C) :
    ∃ e : I → Triple A B C, (∀ i, Below p (e i)) ∧
      ∀ j i, i < j → Below (e i) (e j) ∧ Below (f i (e i)) (e j) := by
  classical
  have h (j : I) (g : ∀ i, i < j → Triple A B C) :
      ∃ d, Below p d ∧ ∀ i (hi : i < j), Below (g i hi) d ∧ Below (f i (g i hi)) d := by
    let t (i : I) : Triple A B C :=
      if hi : i < j then max (g i hi) (f i (g i hi)) else p
    obtain ⟨a,ha⟩ := strict_bound (Branches.level_card.trans_lt K.a) (fun i => (t i).1)
    obtain ⟨b,hb⟩ := strict_bound (Branches.level_card.trans_lt K.largeB) (fun i => (t i).2.1)
    obtain ⟨c,hc⟩ := strict_bound (Branches.level_card.trans_lt K.largeC) (fun i => (t i).2.2)
    have ht (i : I) : Below (t i) (a,b,c) := ⟨ha i,hb i,hc i⟩
    refine ⟨(a,b,c),by simpa [t] using ht j,?_⟩
    intro i hi
    have hi' := ht i
    rw [show t i = g i hi ⊔ f i (g i hi) from dite_eq_left hi] at hi'
    have both {x : Triple A B C} (h : x ≤ g i hi ⊔ f i (g i hi)) : Below x (a,b,c) :=
      ⟨h.1.trans_lt hi'.1,h.2.1.trans_lt hi'.2.1,h.2.2.trans_lt hi'.2.2⟩
    exact ⟨both le_sup_left,both le_sup_right⟩
  choose next hn using h
  let e : I → Triple A B C := wellFounded_lt.fix next
  have he (j : I) : e j = next j (fun i _ => e i) := WellFounded.fix_eq _ _ _
  refine ⟨e,fun i => ?_,fun j i hij => ?_⟩
  · rw [he i]
    exact (hn _ _).1
  · rw [he j]
    exact (hn j (fun i _ => e i)).2 i hij

theorem endpoint_sup [WellFoundedLT A] (h : ℵ₁ < Order.cof A) (e : I → A) :
    ∃ p, IsLUB (range e) p := by
  obtain ⟨a,ha⟩ := strict_bound (Branches.level_card.trans_lt h) e
  have hu : (upperBounds (range e)).Nonempty := by
    refine ⟨a,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (ha i).le
  obtain ⟨p,hp,hm⟩ := wellFounded_lt.has_min _ hu
  exact ⟨p,hp,fun y hy => le_of_not_gt (hm y hy)⟩

/-- The points in a family of positions are independent of the ordinal
parameter. Every countable continuous family avoids the old gaps on a club. -/
structure Supported (H : I → Track A) : Prop where
  fixed : ∃ s : Set A, s.Finite ∧ ∀ ν, (H ν).pts = s
  gap : ∀ T : I → Set A, Small T → ClubFor (fun ν => ∀ x ∈ T ν, x ∉ (H ν).gaps)

/-- A fixed point p dominating the current lower requests. The gap that
would be created by playing this round is also avoided on a club. -/
def Prepared (H : I → Track A) (l : I → A) : Prop :=
  ∃ p, (∀ ν, l ν ≤ p) ∧ ∀ T : I → Set A, Small T →
    ClubFor (fun ν => ∀ x ∈ T ν, ∀ q, (H ν).last = some q → q ≤ x → x < l ν → False)

theorem Supported.step {H : I → Track A} {l : I → A}
    (h : Supported H) (ready : Prepared H l) :
    ∃ p, (∀ ν, l ν ≤ p) ∧ ∀ e : I → A,
      Supported (fun ν => (H ν).add (l ν) p (e ν)) := by
  obtain ⟨s,hs,hp⟩ := h.fixed
  obtain ⟨p,hb,hg⟩ := ready
  refine ⟨p,hb,fun e => ⟨⟨insert p s,hs.insert _,fun ν => ?_⟩,?_⟩⟩
  · exact congrArg (insert p) (hp ν)
  intro T hT
  apply ((h.gap T hT).and (hg T hT)).mono
  rintro ν ⟨old,new⟩ x hx (hmem | ⟨q,hq,hxq,hx'⟩)
  · exact old x hx hmem
  · exact new x hx q hq hxq hx'

theorem prepare [WellFoundedLT A] (h : ℵ₁ < Order.cof A) {H : I → Track A}
    {l e : I → A} (last : ∀ ν, (H ν).last = some (e ν)) (he : StrictMono e)
    (hl : ∀ j i, i < j → l i < e j) : Prepared H l := by
  obtain ⟨p,hp⟩ := endpoint_sup h e
  have hb : ∀ ν, l ν ≤ p := by
    intro ν
    obtain ⟨j,hj⟩ := bound (countable_singleton ν)
    exact (hl j ν (hj _ (mem_singleton _))).le.trans (hp.1 ⟨j,rfl⟩)
  refine ⟨p,hb,?_⟩
  intro T hT
  apply (hT.gap he hp).mono
  intro ν hg x hx q hq hle hlt
  rw [last] at hq
  exact (hg x hx (hlt.trans_le (hb ν))).not_ge ((Option.some.inj hq).trans_le hle)

def Stable (H : I → Position A B C) : Prop :=
  Supported (fun ν => (H ν).1) ∧ Supported (fun ν => (H ν).2.1) ∧
  Supported (fun ν => (H ν).2.2)

def Ready (H : I → Position A B C) (F : Position A B C → Triple A B C) : Prop :=
  Prepared (fun ν => (H ν).1) (fun ν => (F (H ν)).1) ∧
  Prepared (fun ν => (H ν).2.1) (fun ν => (F (H ν)).2.1) ∧
  Prepared (fun ν => (H ν).2.2) (fun ν => (F (H ν)).2.2)

variable [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C]

/-- Given the obstruction for this round and the next one, take all the
diagonal responses at once, keeping precisely the invariant needed to iterate. -/
theorem advance (K : Sizes A B C) {H : I → Position A B C}
    {F : Position A B C → Triple A B C} (G : Position A B C → Triple A B C)
    (h : Stable H) (r : Ready H F) :
    ∃ p, ∃ e : I → Triple A B C, (∀ ν, F (H ν) ≤ p ∧ Below p (e ν)) ∧
      Stable (fun ν => play (H ν) (F (H ν)) p (e ν)) ∧
      Ready (fun ν => play (H ν) (F (H ν)) p (e ν)) G := by
  obtain ⟨a,ha,sa⟩ := h.1.step r.1
  obtain ⟨b,hb,sb⟩ := h.2.1.step r.2.1
  obtain ⟨c,hc,sc⟩ := h.2.2.step r.2.2
  let p := (a,b,c)
  obtain ⟨e,he,hnext⟩ := endpoints K p (fun ν d => G (play (H ν) (F (H ν)) p d))
  refine ⟨p,e,fun ν => ⟨⟨ha ν,hb ν,hc ν⟩,he ν⟩,
    ⟨sa (fun ν => (e ν).1),sb (fun ν => (e ν).2.1),sc (fun ν => (e ν).2.2)⟩,?_⟩
  exact ⟨prepare K.a (e := fun ν => (e ν).1) (fun _ => rfl)
           (fun i j h => (hnext j i h).1.1) (fun j i h => (hnext j i h).2.1),
         prepare K.largeB (e := fun ν => (e ν).2.1) (fun _ => rfl)
           (fun i j h => (hnext j i h).1.2.1) (fun j i h => (hnext j i h).2.2.1),
         prepare K.largeC (e := fun ν => (e ν).2.2) (fun _ => rfl)
           (fun i j h => (hnext j i h).1.2.2) (fun j i h => (hnext j i h).2.2.2)⟩

theorem good_stable (K : Sizes A B C) (P : I → Position A B C → Prop)
    (hp : ∀ ν s t, Weaker s t → P ν t → P ν s)
    (base : ∀ H, Stable H → ClubFor (fun ν => P ν (H ν))) (n : ℕ) :
    ∃ F, ∀ H : I → Position A B C, Stable H → Ready H F →
      ClubFor (fun ν => Good (P ν) (H ν) n) := by
  induction n with
  | zero =>
    choose F _ using fun s => dominate K P hp s 0
    exact ⟨F,fun H h _ => base H h⟩
  | succ n ih =>
    obtain ⟨G,hG⟩ := ih
    choose F hF using fun s => dominate K P hp s n
    refine ⟨F,?_⟩
    intro H h r
    obtain ⟨p,e,hpe,stable,ready⟩ := advance K G h r
    exact (hG _ stable ready).mono fun ν => hF (H ν) ν p (e ν) (hpe ν).1 (hpe ν).2

/-- A club of countable ordinals supports a win at EVERY finite horizon. -/
theorem club_good (K : Sizes A B C) (P : I → Position A B C → Prop)
    (hp : ∀ ν s t, Weaker s t → P ν t → P ν s)
    (base : ∀ H, Stable H → ClubFor (fun ν => P ν (H ν))) :
    ClubFor (fun ν => ∀ n, Good (P ν) initial n) := by
  apply ClubFor.countable
  intro n
  obtain ⟨F,hF⟩ := good_stable K P hp base n
  have supported (D : Type) : Supported (fun _ => (Track.empty : Track D)) :=
    ⟨⟨∅,finite_empty,fun _ => rfl⟩, fun _ _ => ClubFor.all fun _ _ _ h => h⟩
  have prepared {D : Type} [LinearOrder D] (l : D) :
      Prepared (fun _ => (Track.empty : Track D)) (fun _ => l) :=
    ⟨l,fun _ => le_rfl,fun _ _ => ClubFor.all fun _ _ _ _ h => by cases h⟩
  exact hF (fun _ => initial) ⟨supported A,supported B,supported C⟩
    ⟨prepared (F initial).1,prepared (F initial).2.1,prepared (F initial).2.2⟩

/-- Projections of the closure of ν and the three finite sets of chosen points.
For this part of the argument, countability and continuity in ν suffice. -/
structure Hull (A B C : Type) where
  mu : I → Set A → Set B → Set C → Set I
  a : I → Set A → Set B → Set C → Set A
  b : I → Set A → Set B → Set C → Set B
  c : I → Set A → Set B → Set C → Set C
  small : ∀ {x y z}, x.Finite → y.Finite → z.Finite →
    Small (fun ν => mu ν x y z) ∧ Small (fun ν => a ν x y z) ∧
    Small (fun ν => b ν x y z) ∧ Small (fun ν => c ν x y z)

namespace Hull

variable (U : Hull A B C)

def wins (ν : I) (s : Position A B C) : Prop :=
  U.mu ν s.1.pts s.2.1.pts s.2.2.pts ⊆ Iio ν ∧
  (∀ x ∈ U.a ν s.1.pts s.2.1.pts s.2.2.pts, x ∉ s.1.gaps) ∧
  (∀ x ∈ U.b ν s.1.pts s.2.1.pts s.2.2.pts, x ∉ s.2.1.gaps) ∧
  (∀ x ∈ U.c ν s.1.pts s.2.1.pts s.2.2.pts, x ∉ s.2.2.gaps)

omit [LinearOrder A] [LinearOrder B] [LinearOrder C]
    [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C] in
theorem weaken (ν : I) (s t : Position A B C) (h : Weaker s t)
    (w : U.wins ν t) : U.wins ν s := by
  unfold wins
  rw [h.1.1,h.2.1.1,h.2.2.1]
  exact ⟨w.1,fun x hx hg => w.2.1 x hx (h.1.2.2 hg),
    fun x hx hg => w.2.2.1 x hx (h.2.1.2.2 hg),fun x hx hg => w.2.2.2 x hx (h.2.2.2.2 hg)⟩

theorem club (K : Sizes A B C) :
    ClubFor (fun ν => ∀ n, Good (U.wins ν) initial n) := by
  apply club_good K _ U.weaken
  intro H h
  obtain ⟨x,hx,fx⟩ := h.1.fixed
  obtain ⟨y,hy,fy⟩ := h.2.1.fixed
  obtain ⟨z,hz,fz⟩ := h.2.2.fixed
  obtain ⟨hm,ha,hb,hc⟩ := U.small hx hy hz
  apply (hm.below.and ((h.1.gap _ ha).and ((h.2.1.gap _ hb).and (h.2.2.gap _ hc)))).mono
  intro ν hν
  unfold wins
  rw [fx ν,fy ν,fz ν]
  exact hν

end Hull
end Moore.Game
