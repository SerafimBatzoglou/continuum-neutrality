import Neutral.FourSample
/-! Agreement on sufficiently long finite prefixes suffices because
each of the four comparisons has a bound strictly below the row. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

namespace Deck
variable {C D : LadderTable} {η ξ l : O} {X Y : Set c.ToType}

theorem lock (g : LadderAt C η) (lt : ξ < η) :
    ∃ k, ∀ n ≥ k, ∀ D, LadderAt D η → Agree D C η n → ∀ γ ≤ ξ,
      height (D η) γ = height (C η) γ := by
  obtain ⟨k,h⟩ := g.2.2 _ lt
  refine ⟨k+1,fun n l D u e γ t => ?_⟩
  have hk : k < n := l
  have eq (m : ℕ) : m < height (D η) γ ↔ m < height (C η) γ := by
    rw [lt_height_iff u.1.monotone (u.2.2 _ (t.trans_lt lt)),
      lt_height_iff g.1.monotone (g.2.2 _ (t.trans_lt lt))]
    rcases lt_or_ge m n with v|v
    · rw [e m v]
    have z := hk.le.trans v
    exact iff_of_false ((t.trans (h.trans_eq (e k hk).symm)).trans (u.1.monotone z)).not_gt
      ((t.trans h).trans (g.1.monotone z)).not_gt
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((eq _).mp h))
    (le_of_not_gt fun h => (lt_irrefl _) ((eq _).mpr h))

theorem lock_images (g : LadderAt C (otp Y l)) (m : CutBound X Y l) :
    ∃ k, ∀ n ≥ k, ∀ D, LadderAt D (otp Y l) → Agree D C (otp Y l) n →
      ∀ r, imageHeights D X Y l r = imageHeights C X Y l r := by
  obtain ⟨y,hy,v⟩ := m
  obtain ⟨k,h⟩ := lock g (rank_lt hy)
  refine ⟨k,fun n t D s e r => ?_⟩
  ext m
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun hx => ?_
  have u : otp Y x.toOrd.val ≤ otp Y y.toOrd.val :=
    type_mono (fun _ z => ⟨z.1,z.2.trans (v x hx)⟩ : proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)
  rw [h n t D s e _ u]

theorem pass (hc : ω₁ < c) (u : Word) (s : Y.Countable)
    (m : otp X ω₁ < otp Y ω₁) (g : CutBound X Y a ∧ CutBound X Y b ∧ CutBound X Y c)
    (n) (ok : ∀ t ∈ (sample R).live a b Y n, Pass ((sample R).D t) a b hc X Y u) :
    ∀ i ∈ R.live a b Y n, Pass (R.D i) a b hc X Y u := by
  intro i e
  obtain ⟨k,h⟩ := lock (Request.good e.1) m
  obtain ⟨l,f⟩ := lock_images (Request.good e.2.1) g.1
  obtain ⟨p,v⟩ := lock_images (Request.good e.2.2.1) g.2.1
  obtain ⟨q,w⟩ := lock_images (Request.good e.2.2.2) g.2.2
  obtain ⟨t,z,e₀,e₁,e₂,e₃⟩ := rows i e s (k+l+p+q)
  have t₀ := h _ (by omega) _ (Request.good z.1) e₀ _ le_rfl
  have t₁ := f _ (by omega) _ (Request.good z.2.1) e₁
  have t₂ := v _ (by omega) _ (Request.good z.2.2.1) e₂
  have t₃ := w _ (by omega) _ (Request.good z.2.2.2) e₃
  simpa only [Pass,Reading.oscillation,t₀,t₁,t₂,t₃] using ok t z

def SolvesDecks := ∀ d : Deck, ∀ v : d.Valid,
  ∃ a b c, Nonempty (Solution (request d v) a b c)

theorem solves (h : SolvesDecks) : Solves := by
  intro R
  obtain ⟨a,b,c,⟨S⟩⟩ := h _ (valid R)
  refine ⟨a,b,c,⟨S.ma,S.ab,S.bc,S.small,S.chain,S.initial,S.strict,S.indices,S.bounds,?_⟩⟩
  intro δ l n
  obtain ⟨t,u,m⟩ := S.above δ l n
  refine ⟨t,u,fun j k o => ?_⟩
  have z : ∀ i ∈ (sample R).live a b (S.chain.node δ) n,
      Pass ((sample R).D i) a b (S.ma.trans (S.ab.trans S.bc)) (S.chain.node j)
        (S.chain.node δ) ((sample R).word (otp (S.chain.node δ) ω₁)) := m j k o
  rw [word_eq R (count_otp (S.chain.count δ) _)] at z
  exact pass _ _ (S.chain.count δ) (S.strict k) (S.bounds _ _ k) n z

end Deck
end
end Neutral.Compact
