import Moore.OrdinalGame

/-!
# Closing under the data of the game

A single function on finite subsets of c with countable values suffices.
The function depends on the family W and the cuts, and is chosen before
the upper set Y, the finite family of ladder tables and the real.
-/
namespace Moore.Game
open Moore.Reading Set Ordinal

variable {a b c : O} {W : Set (Set c.ToType)} {Y : Set c.ToType} {ι : Type}

def FClosed {Ω : Type} (f : Finset Ω → Set Ω) (Y : Set Ω) : Prop :=
  ∀ t : Finset Ω, ↑t ⊆ Y → f t ⊆ Y

namespace Cuts
variable (K : Cuts a b c) (F : Selection W)

abbrev Moves (a b c : O) := Triple a.ToType b.ToType c.ToType
abbrev State (a b c : O) := Position a.ToType b.ToType c.ToType

noncomputable def coords (l : Moves a b c) : Set c.ToType :=
  {up K.a_le l.1,up K.b_le l.2.1,up (le_refl c) l.2.2}

theorem coords_iff {l : Moves a b c} : K.coords l ⊆ Y ↔ (K.dom Y).Has l := by
  simp [Domain.Has,dom,coords,insert_subset_iff]

theorem coords_fin (l : Moves a b c) : (K.coords l).Finite := by simp [coords]

theorem has_count (hy : Y.Countable) : {l | (K.dom Y).Has l}.Countable :=
  (hy.preimage (up_mono K.a_le).injective).prod
    ((hy.preimage (up_mono K.b_le).injective).prod (hy.preimage (up_mono (le_refl c)).injective))

theorem built_count (hy : Y.Countable) : {s | (K.dom Y).Built s}.Countable := by
  let T := {l // (K.dom Y).Has l}
  let _ : Countable T := (K.has_count hy).to_subtype
  let f : List (T × T × T) → State a b c := List.foldr
    (fun t s => play s t.1.val t.2.1.val t.2.2.val) initial
  apply (countable_range f).mono
  intro s hs
  change (K.dom Y).Built s at hs
  induction hs with
  | initial => exact ⟨[],rfl⟩
  | next _ hl hp he ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨(⟨_,hl⟩,⟨_,hp⟩,⟨_,he⟩) :: t,rfl⟩

theorem support {s : State a b c} (hs : (K.dom Y).Built s) :
    ∃ G : Set c.ToType, G.Finite ∧ G ⊆ Y ∧ ∀ Z, G ⊆ Z → (K.dom Z).Built s := by
  induction hs with
  | initial => exact ⟨∅,finite_empty,empty_subset _,fun _ _ => .initial⟩
  | @next s l p e _ hl hp he ih =>
    obtain ⟨G,hf,hg,h⟩ := ih
    refine ⟨G ∪ K.coords l ∪ K.coords p ∪ K.coords e,
      ((hf.union (K.coords_fin _)).union (K.coords_fin _)).union (K.coords_fin _),?_,?_⟩
    · exact union_subset (union_subset (union_subset hg (K.coords_iff.mpr hl))
        (K.coords_iff.mpr hp)) (K.coords_iff.mpr he)
    intro Z hz
    simp only [union_subset_iff] at hz
    exact .next (h Z hz.1.1.1) (K.coords_iff.mp hz.1.1.2)
      (K.coords_iff.mp hz.1.2) (K.coords_iff.mp hz.2)

noncomputable def region (ν : I) (s : State a b c) :=
  F.hull (K.pins ν s.1.pts s.2.1.pts s.2.2.pts)

theorem region_count (ν : I) {s : State a b c} (h : (K.dom Y).Built s) :
    (K.region F ν s).Countable :=
  F.hull_count ((K.pins_small h.finite.1 h.finite.2.1 h.finite.2.2).count ν)

private theorem bound_for {k : O} (h : k ≤ c) (hk : Cardinal.aleph 1 < Order.cof k.ToType)
    (X : Set c.ToType) :
    ∃ y : c.ToType, X.Countable → y.toOrd.val < k ∧
      ∀ x ∈ proj X k, x.toOrd.val < y.toOrd.val := by
  by_cases hx : X.Countable
  · obtain ⟨y,hy⟩ := count_bound hk (hx.preimage (up_mono h).injective)
    refine ⟨up h y,fun _ => ⟨(up_val h y).trans_lt y.toOrd.property,?_⟩⟩
    intro x hx
    obtain ⟨z,rfl⟩ := up_onto h hx.2
    exact ToType.mk.symm.strictMono (up_mono h (hy z hx.1))
  · exact ⟨up h (Classical.choice (large_nonempty hk)),fun hc => (hx hc).elim⟩

structure Bounds where
  p : I → State a b c → c.ToType
  q : I → State a b c → c.ToType
  r : I → State a b c → c.ToType
  ok : ∀ ν s, (K.region F ν s).Countable →
    ∀ Z, p ν s ∈ Z → q ν s ∈ Z → r ν s ∈ Z →
      CutBound (K.region F ν s) Z a ∧ CutBound (K.region F ν s) Z b ∧ CutBound (K.region F ν s) Z c

theorem bounds : Nonempty (K.Bounds F) := by
  choose p hp using fun ν s => bound_for K.a_le K.sizes.a (K.region F ν s)
  choose q hq using fun ν s => bound_for K.b_le K.sizes.largeB (K.region F ν s)
  choose r hr using fun ν s => bound_for (le_refl c) K.sizes.largeC (K.region F ν s)
  exact ⟨⟨p,q,r,fun ν s hc _ h1 h2 h3 =>
    ⟨⟨_,⟨h1,(hp ν s hc).1⟩,(hp ν s hc).2⟩,⟨_,⟨h2,(hq ν s hc).1⟩,(hq ν s hc).2⟩,
     ⟨_,⟨h3,(hr ν s hc).1⟩,(hr ν s hc).2⟩⟩⟩⟩

variable {K F} (S : Strategy (K.game F)) (B : K.Bounds F)

private noncomputable def baseI : I := ToType.mk ⟨0,omega_pos 1⟩

noncomputable def output (ν : I) (s : State a b c) (n : ℕ) (l : Moves a b c) : Set c.ToType :=
  {up K.mu.le (S.pick ν),B.p ν s,B.q ν s,B.r ν s,
    up (le_refl c) (S.boundB ν n s l.1 l.2.2)} ∪
    K.coords (S.point ν n s l) ∪ K.coords (S.endpoint ν n s l)

noncomputable def op (t : Finset c.ToType) : Set c.ToType :=
  F.pick t ∪ {up K.mu.le baseI} ∪ K.coords S.origin ∪ K.coords S.first ∪
  (⋃ ν ∈ (K.dom ↑t).mu, ⋃ s ∈ {s | (K.dom ↑t).Built s}, ⋃ n : ℕ,
    ⋃ l ∈ {l | (K.dom ↑t).Has l}, output S B ν s n l)

theorem op_count (t : Finset c.ToType) : (op S B t).Countable := by
  have ht := t.countable_toSet
  refine Countable.union ((((F.count t).union (countable_singleton _)).union
    (K.coords_fin _).countable).union (K.coords_fin _).countable) ?_
  apply (ht.preimage (up_mono K.mu.le).injective).biUnion
  intro ν _
  apply (K.built_count ht).biUnion
  intro s _
  apply countable_iUnion
  intro n
  apply (K.has_count ht).biUnion
  intro l _
  exact ((show ({up K.mu.le (S.pick ν),B.p ν s,B.q ν s,B.r ν s,
      up (le_refl c) (S.boundB ν n s l.1 l.2.2)} : Set c.ToType).Countable by simp).union
    (K.coords_fin _).countable).union (K.coords_fin _).countable

variable {S B}
theorem op_closed (hc : FClosed (op S B) Y) :
    FClosed F.pick Y ∧ Inside S (K.dom Y) ∧
    ∀ ν ∈ (K.dom Y).mu, ∀ s, (K.dom Y).Built s →
      CutBound (K.region F ν s) Y a ∧ CutBound (K.region F ν s) Y b ∧
        CutBound (K.region F ν s) Y c := by
  have h := hc ∅ (by simp)
  simp only [op,union_subset_iff,singleton_subset_iff] at h
  have ho := K.coords_iff.mp h.1.1.2
  have hd := K.coords_iff.mp h.1.2
  have hh {ν s n l} (hν : ν ∈ (K.dom Y).mu) (hs : (K.dom Y).Built s)
      (hl : (K.dom Y).Has l) : output S B ν s n l ⊆ Y := by
    obtain ⟨G,hf,hg,hG⟩ := K.support hs
    have ft := (hf.union (K.coords_fin l)).insert (up K.mu.le ν)
    have ht : ↑ft.toFinset ⊆ Y := by
      rw [ft.coe_toFinset]
      exact insert_subset hν (union_subset hg (K.coords_iff.mpr hl))
    apply Subset.trans _ (hc _ ht)
    apply Subset.trans _ subset_union_right
    rw [ft.coe_toFinset]
    have hl' := K.coords_iff.mp ((subset_union_right (s := G) (t := K.coords l)).trans
      (subset_insert (up K.mu.le ν) _))
    have hs' := hG (insert (up K.mu.le ν) (G ∪ K.coords l)) (subset_union_left.trans (subset_insert (up K.mu.le ν) _))
    intro x hx
    exact mem_iUnion₂.mpr ⟨ν,mem_insert _ _,mem_iUnion₂.mpr ⟨s,hs',
      mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨l,hl',hx⟩⟩⟩⟩
  refine ⟨fun t ht => ?_,⟨⟨baseI,h.1.1.1.2⟩,?_,ho,hd,?_,?_⟩,?_⟩
  · have h' := hc t ht
    simp only [op,union_subset_iff] at h'
    exact h'.1.1.1.1
  · intro i hi
    exact hh (n := 0) hi .initial ho (by simp [output])
  · intro ν n s l hν hs hl
    have hx := hh (n := n) hν hs hl
    simp only [output,union_subset_iff] at hx
    exact ⟨K.coords_iff.mp hx.1.2,K.coords_iff.mp hx.2⟩
  · intro ν n s x z hν hs hx hz
    exact hh (n := n) (l := (x,S.origin.2.1,z)) hν hs ⟨hx,ho.2.1,hz⟩ (by simp [output])
  · intro ν hν s hs
    have hx := hh (n := 0) hν hs ho
    exact B.ok ν s (K.region_count F ν hs) Y (hx (by simp [output]))
      (hx (by simp [output])) (hx (by simp [output]))

/-- The function on finite subsets is chosen before the ladder tables and
the real. Its closed sets enjoy simultaneous oscillation, including success
at a genuine member W_t for some finite subset t of Y. -/
theorem oscillation (K : Cuts a b c) (hw : Unbounded W)
    (shape : ∀ X ∈ W, InitialMu X) :
    ∃ (F : Selection W) (f : Finset c.ToType → Set c.ToType), (∀ t, (f t).Countable) ∧
    ∀ Y, InitialMu Y → FClosed f Y →
    ∀ (ι : Type) [Finite ι] (D : ι → LadderTable), Ladders a b Y D →
    ∀ u : ℕ → Bool, ∃ t : Finset c.ToType, ↑t ⊆ Y ∧ F.pick t ⊆ Y ∧
      ∀ i, PairOK (D i) a b (F.pick t) Y ∧ Pass (D i) a b K.mu (F.pick t) Y u := by
  obtain ⟨F⟩ := selection hw
  obtain ⟨S⟩ := K.strategy_exists F
  obtain ⟨B⟩ := K.bounds F
  refine ⟨F,op S B,op_count S B,?_⟩
  intro Y hy hc ι _ D hd u
  obtain ⟨closed,J,hb⟩ := op_closed hc
  obtain ⟨ν,hν,s,hs,hx,hlt,pass⟩ := K.intermediate F J hy closed hd u
  let X := K.region F ν s
  obtain ⟨ha,hb',hc'⟩ := hb ν hν s hs
  have ok (i : ι) : PairOK (D i) a b X Y :=
    ⟨hx,hy,hlt,hd.mu i,ha,hb',hc',hd.a i,hd.b i,hd.c i⟩
  obtain ⟨g,hf,hg,he⟩ := finite_guards K.mu D (fun _ => Y) ok
  obtain ⟨t,ht,hgt,htx⟩ := F.guard hf hg
  have hty := ht.trans (K.pins_sub hy hν hs)
  refine ⟨t,hty,closed t hty,?_⟩
  intro i
  have hμ := shape _ (F.mem t)
  refine ⟨?_,(he _ hμ hgt htx i u).mpr (pass i)⟩
  have sub (k : O) : proj (F.pick t) k ⊆ proj X k := fun _ h => ⟨htx h.1,h.2⟩
  have cb (k : O) (h : CutBound X Y k) : CutBound (F.pick t) Y k := by
    obtain ⟨y,hy,h⟩ := h
    exact ⟨y,hy,fun x hx => h x (sub k hx)⟩
  exact ⟨hμ,hy,(type_mono (sub ω₁)).trans_lt hlt,hd.mu i,cb _ ha,cb _ hb',cb _ hc',
    hd.a i,hd.b i,hd.c i⟩

end Cuts
end Moore.Game
