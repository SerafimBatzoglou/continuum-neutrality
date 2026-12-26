import PaperII.SemiTree

/-! # Comparison and dense branching

At a fixed coordinate the support deadline bounds the number of
further choices before that letter must be covered or blank. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {X : Type}
namespace Branching

variable {G : Process W B X} {x y z : X}
namespace Tree
variable {F : Tree G}

def localPlan (G : Process W B X) (q : Whole L) (y : X) :=
  paste (G.cut y) (G.start y) q

structure Ready (F : Tree G) (x : X) (q : Whole L) : Prop where
  cd : Coded W B
  low : Lower B
  mix : ∀ i ∈ B, F.Commits (i := i) x (q.val i)

theorem take_letter (u : Ready F x q) (p : F.Path x y) (h : F.edge y z)
    (m : i ∈ G.cut z) (k : i ∉ G.cut y) (l : Le W (G.cut y) r (G.start z))
    (v : Le W (Iio i) r (G.start z)) :
    (W i).le (r.cut i,(localPlan G q y).val i) ((G.start z).view i) := by
  have eq : (localPlan G q y).val i = q.val i := ite_eq_right k
  rw [eq]
  exact (W i).le_trans _ _ _ (u.mix _ (G.sub _ m) y z ⟨p,h,k,m⟩ _ l)
    ((u.cd.valid i (G.sub _ m)).same v.cut _)

theorem to_child (u : Ready F x q) (p : F.Path x y) (h : F.edge y z)
    (d : A ⊆ B) (a : Lower A) (l : Le W (G.cut y) r (G.start z))
    (s : Le W A r (localPlan G q y)) : Le W A r (localPlan G q z) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    have v : Le W (Iio i) r (localPlan G q z) := fun j n => ih j n (a _ m n)
    by_cases k : i ∈ G.cut z
    · unfold localPlan
      rw [(paste_agree _ _ _).view (G.low z) k]
      by_cases n : i ∈ G.cut y
      · exact l i n
      have t := v.trans (((paste_agree _ _ _).sub (G.low z i k)).le W (lower_io i))
      exact (W i).le_trans _ _ _
        (by
          obtain ⟨_,_,_,e⟩ := u.cd i (d m)
          let _ := W.before i
          have j := s i m
          rw [e] at j ⊢
          exact ⟨le_rfl,j.2⟩) (take_letter u p h k n l t)
    have n : i ∉ G.cut y := fun t => k (G.grow (F.step h) t)
    exact u.cd.rebase (d m) (s i m) v ((ite_eq_right k).trans (ite_eq_right n).symm)

theorem branch (u : Ready F x q) (p : F.Path x y) (d : A ⊆ B) (a : Lower A)
    (k : G.cut y ⊆ A) (l : Le W A r (localPlan G q y)) :
    ∃ z, F.edge y z ∧ ∃ t, Le W A t r ∧ Le W (G.cut y) t (G.start z) ∧
      Le W A t (localPlan G q z) := by
  obtain ⟨z,h,v,s,o⟩ := F.dense y r ((l.sub k).trans
    ((paste_agree _ _ _).le _ (G.low y)))
  have j := paste_le (fun i w => u.cd.valid i (d w)) (G.low y) a s
  have w := ((paste_agree _ _ r).le _ (G.low y)).trans o
  exact ⟨z,h,_,j,w,to_child u p h d a w (j.trans l)⟩

theorem compare (u : Ready F x q) (p : F.Path x y) :
    Le W B (localPlan G q y) (G.goal y) := by
  suffices ∀ i ∈ B, ∀ y, F.Path x y →
      (W i).le ((localPlan G q y).view i) ((G.goal y).view i) from fun i m => this i m y p
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    have ib := u.low _ m
    have prev (y) (h : F.Path x y) : Le W (Iio i) (localPlan G q y) (G.goal y) :=
      fun j l => ih j l (ib l) y h
    let P (y : X) := (W i).le ((localPlan G q y).view i) ((G.goal y).view i)
    have run (y : X) (p : F.Path x y)
        (rec : ∀ z, F.edge y z → G.depth y < G.number i → P z) : P y := by
      unfold P
      by_cases w : (G.goal y).val i = none
      · change (W i).le _ ((G.goal y).cut i,(G.goal y).val i)
        rw [w]
        exact (u.cd.valid i m).empty (prev y p).cut
      by_cases h : i ∈ G.cut y
      · unfold localPlan
        rw [(paste_agree _ _ _).view (G.low y) h]
        exact G.init _ _ h
      apply u.cd.regular i m _ _ (prev y p)
      intro t l
      have yc := before_missing (G.low _) h
      obtain ⟨z,e,r,o,d,g⟩ := branch u p ib (lower_io i) yc l
      have a := F.step e
      have cmp : (W i).le (r.cut i,(localPlan G q y).val i) ((G.goal z).view i) := by
        by_cases j : i ∈ G.cut z
        · have f := g.trans (((paste_agree _ _ _).sub (G.low _ i j)).le W (lower_io i))
          exact (W i).le_trans _ _ _ (take_letter u p e j h d f) (G.init _ i j)
        have k := lt_of_not_ge (fun o => j (G.early a i m o w))
        have same : (localPlan G q y).val i = (localPlan G q z).val i :=
          (ite_eq_right h).trans (ite_eq_right j).symm
        rw [same]
        exact (W i).le_trans _ _ _ ((u.cd.valid i m).same g.cut _)
          (rec z e k)
      have v := G.shrink a i m
      have pre := u.cd.paste ib (G.low _) (lower_io i) d (g.trans (prev z (p.extend e)))
      obtain ⟨_,_,_,eq⟩ := u.cd i m
      let _ := W.before i
      rw [eq] at cmp
      have y' : (paste (G.cut y) (G.start z) (G.goal z)).val i = (G.goal z).val i :=
        ite_eq_right h
      refine ⟨r,o,(W i).le_trans _ _ _ ?_ v⟩
      rw [eq]
      refine ⟨pre.cut,?_⟩
      unfold Plan.view
      rw [y']
      exact cmp.2
    have step (n : ℕ) : ∀ y, F.Path x y → G.number i ≤ G.depth y + n → P y := by
      induction n with
      | zero => exact fun y p l => run y p (fun _ _ h => by omega)
      | succ n rec =>
        intro y p l
        apply run y p
        exact fun z e _ => rec z (p.extend e) (by have := G.more (F.step e); omega)
    exact fun y p => step (G.number i) y p (by omega)

theorem serves (u : Ready F x q) (p : F.Path x y) (k : ℕ) :
    G.need y k (localPlan G q y) := by
  have step (n : ℕ) : ∀ y, F.Path x y → k ≤ G.depth y + n →
      ∀ v, Le W B v (localPlan G q y) → ∃ t, Le W B t v ∧ G.need y k t := by
    induction n with
    | zero =>
      intro y p l v h
      obtain ⟨z,e,r,o,d,g⟩ := branch u p Subset.rfl u.low (G.sub _) h
      have j := u.cd.paste Subset.rfl (G.low _) u.low d (g.trans (compare u (p.extend e)))
      exact ⟨r,o,G.meet (F.step e) k l r j⟩
    | succ n ih =>
      intro y p l v h
      obtain ⟨z,e,r,o,d,g⟩ := branch u p Subset.rfl u.low (G.sub _) h
      obtain ⟨t,m,a⟩ := ih _ (p.extend e) (by have := G.more (F.step e); omega) r g
      have j := u.cd.paste Subset.rfl (G.low _) u.low d (g.trans (compare u (p.extend e)))
      exact ⟨t,m.trans o,G.inherit (F.step e) k t (m.trans j) a⟩
  exact G.regular y k _ (step k _ p (by omega))

end Tree

theorem fusion (G : Process W B X) (cd : Coded W B) (b : Lower B) (x : X) :
    ∃ q, Agree (G.cut x) (G.start x) q ∧ Le W B q (G.goal x) ∧ ∀ k, G.need x k q := by
  obtain ⟨F⟩ := tree G
  obtain ⟨q,a⟩ := F.mix_all x cd b
  have u : F.Ready x q := ⟨cd,b,a⟩
  exact ⟨Tree.localPlan G q x,(paste_agree _ _ _).symm,Tree.compare u .root,
    fun k => Tree.serves u .root k⟩
end Branching

end
end PaperII.Towers
