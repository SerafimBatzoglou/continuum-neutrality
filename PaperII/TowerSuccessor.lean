import PaperII.TowerIntervals

/-! # Successors in the two well orders -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

theorem Frame.equal (f : Frame W T D ok K) (a : Lower A)
    (s : Family (Cell L)) : Moves W T s A A p p := by
  intro r h l
  have w := (paste_agree A r p).le W a
  exact ⟨fun m u => f.down (h m u) w,w.trans l⟩

theorem Frame.next (f : Frame W T D ok K) (d : Iic i ⊆ D)
    (ih : Across W T (Iio i) ok K) : Across W T (Iic i) ok K := by
  intro J _ _ _ _ M z hb A ha a ab p hp
  by_cases y : i ∈ A
  · have h : Iic i ⊆ A := by
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a _ y k
      exact y
    rw [Subset.antisymm h ab]
    exact ⟨p,f.equal a _⟩
  have h := before_missing a y
  have c := f.closed _ (z.good ⊥)
  have g := c.greatest i hb
  obtain ⟨q,u⟩ := ih M z (c.known i g) A ha a h p hp
  obtain ⟨t,v⟩ := f.step i (d (le_refl i)) _ z g p hp
  refine ⟨paste A p (paste (Iio i) q t),?_⟩
  intro r m l
  rw [Hull.Context.combine h]
  exact v _ (u r m l).1 (u r m l).2


variable {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
    {M : J → Model L}

omit [Countable J] [WellFoundedLT J] [OrderBot J] in
theorem Frame.remember_piece (f : Frame W T D ok K) (z : Chain ok K M)
    (pieces : Pieces W T B M) {i j : J} (l : i < j) (b : B ∈ spans (M i))
    (e : A ∈ spans (M i)) (a : Lower A) (ab : A ⊆ B) (h : p ∈ plans (M i)) :
    ∃ q ∈ plans (M j), Agree A p q ∧ Moves W T (M '' Ico i j) A B p q := by
  apply f.remember _ _ (z.prior _ _ _ l.le le_rfl) _ (z.mono l.le e)
    _ (z.mono l.le b) _ (z.mono l.le h)
  exact pieces i j l b A e a ab p h

omit [Countable J] [WellFoundedLT J] in
theorem Frame.final_model (f : Frame W T D ok K) (z : Chain ok K M)
    (b : Lower B) (d : B ⊆ D) (pieces : Pieces W T B M) (j : J) (g : ∀ i, i ≤ j) :
    Respond W T B (range M) (M ⊥) := by
  intro hb A ha a ab p hp
  by_cases e : ⊥ = j
  · have eq : range M = {M ⊥} := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        rw [le_antisymm ((g i).trans_eq e.symm) bot_le]
        exact mem_singleton _
      rintro rfl
      exact mem_range_self _
    rw [eq]
    exact f.alone _ (z.good _) _ ha _ hb a b ab d _ hp
  obtain ⟨q,y,u,v⟩ := f.remember_piece z pieces (lt_of_le_of_ne bot_le e) hb ha a ab hp
  obtain ⟨t,w⟩ := f.alone _ (z.good j) _ (z.mono bot_le ha) _ (z.mono bot_le hb)
    a b ab d _ y
  refine ⟨t,?_⟩
  intro r m l
  have left := v r (by rintro _ ⟨i,_,rfl⟩; exact m _ (mem_range_self _)) l
  have right := w r (by rintro _ rfl; exact m _ (mem_range_self _)) (l.trans (u.le _ a))
  have lt := f.code.paste d a b ((paste_agree A r t).le W a) right.2
  refine ⟨?_,lt.trans left.2⟩
  rintro _ ⟨i,rfl⟩
  rcases lt_or_eq_of_le (g i) with k|rfl
  · exact f.down (left.1 _ ⟨i,⟨bot_le,k⟩,rfl⟩) lt
  exact right.1 _ (mem_singleton _)

end
end PaperII.Towers
