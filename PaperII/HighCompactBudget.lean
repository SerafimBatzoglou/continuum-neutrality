import PaperII.HighCompactFinite

/-! # A uniform finite list at each place of a countable sequence -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter Neutral
open scoped Classical
noncomputable section
variable {P X Z : Type} [Preorder P] (t : Local.Traces P)
namespace Envelope

structure Budget (m : ℕ) where
  cost : ℕ → ℝ
  pos : ∀ k, 0 < cost k
  bound : ∀ s : Finset ℕ, ∑ k ∈ s, cost k ≤ 1 / ((m : ℝ) + 1)

def budget (m : ℕ) : Budget m := Classical.choice <| by
  let ε : NNReal := 1 / ((m : NNReal) + 1)
  obtain ⟨b,v,c,h,g⟩ := NNReal.exists_pos_sum_of_countable (ε := ε)
    (by unfold ε; positivity) ℕ
  have l := NNReal.hasSum_coe.mpr h
  refine ⟨fun i => b i,fun i => NNReal.coe_pos.mpr (v i),fun s => ?_⟩
  apply le_trans (l.summable.sum_le_tsum s (fun _ _ => NNReal.coe_nonneg _))
  rw [l.tsum_eq]
  simpa [ε] using (NNReal.coe_le_coe.mpr g.le)

theorem estimate (m : ℕ) (f : ℕ → Random.Event X)
    (h : ∀ k, vol (f k) ≤ (budget m).cost k) :
    vol (⨆ k, f k) ≤ 1 / ((m : ℝ) + 1) := by
  rw [vol_finite]
  apply ciSup_le
  intro s
  refine le_trans ?_ ((budget m).bound s)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s e ih =>
    have l : (⨆ i : ↥(insert k s), f i.val) ≤ f k ⊔ ⨆ j : s, f j.val := by
      apply iSup_le
      rintro ⟨i,y⟩
      rcases Finset.mem_insert.mp y with rfl | o
      · exact le_sup_left
      exact le_sup_of_le_right (le_iSup (fun j : s => f j.val) ⟨i,o⟩)
    rw [Finset.sum_insert e]
    exact (vol_mono l).trans ((vol_union ..).trans (add_le_add (h k) ih))

variable (A : ℕ → Mix.Name (Cond P X) Z)
def row (m k : ℕ) : ListAt t (A k) ((budget m).cost k) :=
  Classical.choice (lists t (A k) ((budget m).pos k))

theorem hit (a : Cond P X) :
    ∃ b ≤ a, ∃ m : ℕ, ∀ k, (row t A m k).hit.atCond b := by
  let V m := ⨅ k, (row t A m k).hit
  let f m (G : Point P) := ⨅ k, val t (row t A m k).hit G
  have v (m) : Depicts (V m) (f m) := Depicts.all (fun k => depicts t (row t A m k).hit)
  have e (m : ℕ) : ∀ᶠ G in generic a.stem, vol (f m G)ᶜ ≤ 1 / ((m : ℝ) + 1) := by
    filter_upwards [eventually_countable_forall.mpr fun k => (row t A m k).bound a.stem] with G w
    unfold f
    rw [compl_iInf]
    exact estimate m _ w
  by_contra! h
  have z (m) : (V m)ᶜ.atCond a := by
    intro b g r
    obtain ⟨k,s⟩ := h b g m
    exact s ((Value.all_at ..).mp r k)
  obtain ⟨G,d,g,u⟩ := (a.pos.and ((eventually_countable_forall.mpr e).and
    (eventually_countable_forall.mpr fun m => ((Depicts.compl t (v m)).at_iff a).mp (z m)))).exists
  obtain ⟨m,y⟩ := exists_nat_one_div_lt (vol_pos.mpr d)
  exact y.not_ge ((vol_mono (u m)).trans (g m))

end Envelope
end
end PaperII.HighRandom
