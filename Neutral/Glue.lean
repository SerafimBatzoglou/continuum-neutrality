import Neutral.Chains
/-! The union of the descending approximations, with the model projection
appended at the first missing index, is itself a condition. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Set
noncomputable section
variable {a b c : O} {K : Cuts a b c} {R : Request} {Y : Set c.ToType}

structure Run (P : ℕ → Condition R K) (Y : Set c.ToType) : Prop where
  down : ∀ n, P (n+1) ≤ P n
  rise : ∀ n, (P n).top < (P (n+1)).top
  within : ∀ n, Ahead a b (P n).last Y
  covers : ∀ x ∈ Y, ∃ n, x ∈ (P n).last
  writes : ∀ n, ∀ i ≤ (P (n+1)).top, (P n).top < i → R.test K Y n ((P (n+1)).F i)

theorem Run.fuse (y : Shape Y) {P : ℕ → Condition R K} (w : Run P Y) :
    ∃ q, ∀ n, q ≤ P n := by
  have dec : Antitone P := antitone_nat_of_succ_le w.down
  have d : DirectedOn (· ≥ ·) (range P) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,mem_range_self (max i j),dec (le_max_left _ _),dec (le_max_right _ _)⟩
  obtain ⟨L,e⟩ := Condition.join d
  obtain ⟨δ,l,t,cof⟩ := limit_of_increasing (fun n => (P n).top) w.rise
  let F := Function.update L δ Y
  have atY : F δ = Y := Function.update_self ..
  have old (n i) (h : i ≤ (P n).top) : F i = (P n).F i :=
    (Function.update_of_ne (h.trans_lt (t n)).ne Y L).trans (e _ (mem_range_self n) _ h)
  have last (n) : F (P n).top = (P n).last := old n _ le_rfl
  have over (i) (h : i < δ) : Ahead a b (F i) Y := by
    obtain ⟨n,s⟩ := cof i h
    rw [old n i s.le]
    exact (w.within n).shrink ((P n).sub s.le le_rfl)
  have valid (j) (h : j < δ) (m : Limit j) :
      (∀ x ∈ F j, ∃ i < j, x ∈ F i) ∧ R.Tail K F j := by
    obtain ⟨n,s⟩ := cof j h
    exact (P n).merge s.le (fun i u => old n i (u.trans s.le)) m
  refine ⟨⟨δ,F,?_,?_,?_,?_⟩,fun n => ⟨(t n).le,old n⟩⟩
  · intro i h
    obtain rfl|v := eq_or_lt_of_le h
    · rwa [atY]
    obtain ⟨n,s⟩ := cof i v
    rw [old n i s.le]
    exact (P n).shape i s.le
  · intro j h i u
    obtain rfl|v := eq_or_lt_of_le h
    · rw [atY]; exact over i u
    obtain ⟨n,s⟩ := cof j v
    rw [old n i (u.trans s).le,old n j s.le]
    exact (P n).strict j s.le i u
  · intro j h m
    obtain rfl|v := eq_or_lt_of_le h
    · rw [atY]
      intro x hx
      obtain ⟨n,p⟩ := w.covers x hx
      exact ⟨_,t n,by rwa [last n]⟩
    exact (valid j v m).1
  · intro j h m
    obtain e'|v := eq_or_lt_of_le h
    · subst j
      intro n
      refine ⟨_,t n,?_⟩
      intro i hi p
      obtain ⟨q,z⟩ := cof i hi
      obtain ⟨k,hk,min⟩ := wellFounded_lt.has_min {k : ℕ | i ≤ (P (k+1)).top}
        ⟨q,z.le.trans (w.rise q).le⟩
      have s : (P k).top < i := by
        cases k with
        | zero => exact ((dec (Nat.zero_le n)).1).trans_lt p
        | succ k => exact lt_of_not_ge (fun o => min k o (Nat.lt_succ_self _))
      have le : n ≤ k := by
        by_contra! b
        exact p.not_ge (hk.trans (dec (Nat.succ_le_of_lt b)).1)
      rw [atY,old (k+1) i hk]
      exact R.lower K le (w.writes k i hk s)
    exact (valid j v m).2
end
end Neutral.Compact
