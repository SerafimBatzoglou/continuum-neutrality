import Neutral.Rows
/-! Finite fingerprints preserve all height calculations across a bounded cut. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
noncomputable section
variable {ι : Type} {D : ι → LadderTable} {η a b c k : O} {X Y : Set c.ToType}

theorem Row.signature (R : Row D η) {ξ : O} (h : ξ < η) :
    ∃ (J : Type 1) (_ : Finite J) (p : ι → J), ∀ i j, p i = p j →
      ∀ γ ≤ ξ, height (D i η) γ = height (D j η) γ := by
  obtain ⟨n,hn⟩ := R.reach _ h
  let S (r : Fin n) := range (fun i => D i η r.val)
  have inst (r : Fin n) : Finite (S r) := (R.finite r.val).to_subtype
  let f : ι → ∀ r : Fin n, S r := fun t r => ⟨D t η r.val,mem_range_self t⟩
  refine ⟨_,inferInstance,f,?_⟩
  intro i j e γ l
  have eq (k : ℕ) : k < height (D i η) γ ↔ k < height (D j η) γ := by
    rw [lt_height_iff (R.good i).1.monotone ⟨n,l.trans (hn i)⟩,
        lt_height_iff (R.good j).1.monotone ⟨n,l.trans (hn j)⟩]
    rcases lt_or_ge k n with v|v
    · rw [show D i η k = D j η k from congrArg Subtype.val (congrFun e ⟨k,v⟩)]
    · have high (i : ι) := (l.trans (hn i)).trans ((R.good i).1.monotone v)
      exact iff_of_false (high i).not_gt (high j).not_gt
  exact le_antisymm (le_of_not_gt (fun t => (lt_irrefl _) ((eq _).mp t)))
    (le_of_not_gt (fun t => (lt_irrefl _) ((eq _).mpr t)))

theorem Row.images (R : Row D (otp Y k)) (h : CutBound X Y k) :
    ∃ (J : Type 1) (_ : Finite J) (p : ι → J), ∀ i j, p i = p j →
      ∀ Z ⊆ X, ∀ n, imageHeights (D i) Z Y k n = imageHeights (D j) Z Y k n := by
  obtain ⟨y,hy,b⟩ := h
  obtain ⟨J,s,p,a⟩ := R.signature (rank_lt hy)
  refine ⟨J,s,p,?_⟩
  intro i j e Z u n
  ext m
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun hx => ?_
  have l := b x ⟨u hx.1,hx.2⟩
  have r : otp Y x.toOrd.val ≤ otp Y y.toOrd.val :=
    type_mono (fun _ h => ⟨h.1,h.2.trans l⟩ : proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)
  rw [a i j e _ r]

theorem Family.tests [Nonempty ι] (P : Family D a b Y) (hc : ω₁ < c)
    (ok : ∀ i, PairOK (D i) a b X Y) :
    ∃ (J : Type 1) (_ : Finite J) (p : ι → J), ∀ i j, p i = p j →
      ∀ Z ⊆ X, ∀ u, Pass (D i) a b hc Z Y u ↔ Pass (D j) a b hc Z Y u := by
  obtain ⟨t⟩ := ‹Nonempty ι›
  obtain ⟨M,m,f,l⟩ := P.mu.signature (ok t).below
  obtain ⟨A,aa,g,p⟩ := P.a.images (ok t).first
  obtain ⟨B,bb,h,q⟩ := P.b.images (ok t).second
  obtain ⟨C,cc,k,r⟩ := P.c.images (ok t).third
  refine ⟨M × A × B × C,inferInstance,fun i => (f i,g i,h i,k i),?_⟩
  intro i j e Z z u
  simp only [Prod.mk.injEq] at e
  have sub : otp Z ω₁ ≤ otp X ω₁ :=
    type_mono (fun _ h => ⟨z h.1,h.2⟩ : proj Z ω₁ ⊆ proj X ω₁)
  simp only [Pass,oscillation,l i j e.1 _ sub,p i j e.2.1 Z z,
    q i j e.2.2.1 Z z,r i j e.2.2.2 Z z]

theorem Family.guards [Nonempty ι] (P : Family D a b Y) (hc : ω₁ < c)
    (ok : ∀ i, PairOK (D i) a b X Y) :
    ∃ g : Set c.ToType, g.Finite ∧ g ⊆ X ∧
      ∀ Z, InitialMu Z → g ⊆ Z → Z ⊆ X →
        ∀ i u, Pass (D i) a b hc Z Y u ↔ Pass (D i) a b hc X Y u := by
  obtain ⟨J,s,p,hp⟩ := P.tests hc ok
  have inst : Finite (range p) := inferInstance
  choose e he using fun j : range p => j.property
  obtain ⟨G,f,l,v⟩ := finite_guards hc (D ∘ e) (fun _ => Y) (fun i => ok (e i))
  refine ⟨G,f,l,?_⟩
  intro Z z g u i w
  let j := rangeFactorization p i
  have eq := hp (e j) i (he j)
  exact (eq Z u w).symm.trans ((v Z z g u j w).trans (eq X (Subset.refl X) w))
open Moore.Game.Cuts
variable {W : Set (Set c.ToType)}

/-- Compact-family version of Moore.Game.Cuts.oscillation. -/
theorem oscillation (K : Cuts a b c) (hw : Unbounded W)
    (shape : ∀ X ∈ W, InitialMu X) :
    ∃ (F : Selection W) (f : Finset c.ToType → Set c.ToType), (∀ t, (f t).Countable) ∧
    ∀ Y, InitialMu Y → FClosed f Y →
    ∀ (ι : Type) [Nonempty ι] (D : ι → LadderTable), Family D a b Y →
    ∀ u : ℕ → Bool, ∃ t : Finset c.ToType, ↑t ⊆ Y ∧ F.pick t ⊆ Y ∧
      ∀ i, PairOK (D i) a b (F.pick t) Y ∧ Pass (D i) a b K.mu (F.pick t) Y u := by
  obtain ⟨F⟩ := selection hw
  obtain ⟨S⟩ := K.strategy_exists F
  obtain ⟨B⟩ := K.bounds F
  refine ⟨F,op S B,op_count S B,?_⟩
  intro Y hy hc ι _ D hd u
  obtain ⟨closed,J,hb⟩ := op_closed hc
  obtain ⟨ν,hν,s,hs,hx,hlt,pass⟩ := intermediate K F J hy closed hd u
  let X := K.region F ν s
  obtain ⟨ha,hb',hc'⟩ := hb ν hν s hs
  have ok (i : ι) : PairOK (D i) a b X Y :=
    ⟨hx,hy,hlt,hd.mu.good i,ha,hb',hc',hd.a.good i,hd.b.good i,hd.c.good i⟩
  obtain ⟨g,hf,hg,he⟩ := hd.guards K.mu ok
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
  exact ⟨hμ,hy,(type_mono (sub ω₁)).trans_lt hlt,hd.mu.good i,cb _ ha,cb _ hb',cb _ hc',
    hd.a.good i,hd.b.good i,hd.c.good i⟩

end
end Neutral.Compact
