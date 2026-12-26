import PaperII.CHSecondWork

/-! # Sparse prescriptions at the upper end of a tower segment -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

open Moore.Iteration.Skolem (Often Rule Outputs)
namespace Stages
open HighPath.Tag (past before next after)

variable {c : Mix.Coding T.system E} {M : ModelOf c} {m n : Base P E}

def Can (T : Task P) (δ : I) (p : P) :=
  ∃ L : Ladder δ, ∃ z : Word, ∀ f : Writer, Writes (f ∘ L.seq) z → (T.test δ f).atCond p

variable {x : Node T} {F : Set I} {w : Writer}

theorem fill (h : Can T δ p) (low : s.top < δ) (fin : F.Finite) (ok : Honors F w s) :
    ∃ (D : Set I) (v : Writer), Sparse δ D ∧ Honors D v s ∧
      ∀ t : Part, t.top = δ → Honors D v t → Honors F w t ∧ (T.test δ t.words).atCond p := by
  obtain ⟨L,z,h⟩ := h
  let D := (F ∩ Iio δ) ∪ (range L.seq ∩ Ici s.top)
  let v := fun i => if i ∈ F then w i else piece z (ListStep.width L i)
  have sp : Sparse δ D := by
    refine ⟨union_subset inter_subset_right (inter_subset_left.trans L.sparse.1),?_⟩
    intro i hi
    exact ((fin.union (L.sparse.2 i hi))).subset fun _ m =>
      m.1.elim (fun l => Or.inl l.1) (fun r => Or.inr ⟨r.1,m.2⟩)
  have r : Honors D v s := by
    intro i hi l
    have a := hi.elim (fun a => a.1) (fun b => (l.not_ge b.2).elim)
    exact (ok i a l).trans (ite_eq_left a).symm
  refine ⟨D,v,sp,r,?_⟩
  intro t ht e
  refine ⟨fun i a l => (e i (.inl ⟨a,l.trans_eq ht⟩) l).trans (ite_eq_left a),h t.words ?_⟩
  obtain ⟨m,hm⟩ := finite_tail L fin
  obtain ⟨n,hn⟩ := L.tail low
  have same (k) (hk : max m n ≤ k) :
      (t.words ∘ L.seq) k = piece z (ListStep.width L (L.seq k)) :=
    (e _ (.inr ⟨⟨k,rfl⟩,(hn k (max_le_iff.mp hk).2).le⟩) ((L.low k).trans_eq ht.symm)).trans
      (ite_eq_right (hm k (max_le_iff.mp hk).1))
  constructor
  · refine ⟨max m n,fun k hk => ?_⟩
    rw [same _ hk]; exact fun _ => rfl
  intro k
  refine ⟨max (max m n) k,fun j hj => ?_⟩
  rw [same j (max_le_iff.mp hj).1]
  exact width_large L (L.low j) (L.inc.monotone (max_le_iff.mp hj).2)

theorem single (tot : Total P) (k : ReadyAt M p) (h : Can T M.height p)
    (a : Lives M p x) (fin : F.Finite) (ok : Honors F w x.data) :
    ∃ t, (T.valid t).atCond p ∧ t ≤ x.data ∧ t.top = M.height ∧ Honors F w t ∧ All M p t := by
  have b := M.knows a.2
  obtain ⟨D,v,sp,i,r⟩ := fill h (M.inside.low _ b.2) fin ok
  have o : Live M.inside (insideAt M p) D v x := ⟨⟨b.1,a.1⟩,b.2,i⟩
  obtain ⟨C,l⟩ := ladder_exists
  obtain ⟨H,m,f,u,e⟩ := build tot k sp M.blank o (points C l M.limit)
  let t := part M.height f
  have ht : Honors D v t := fun i b s => (read_part _ _ s).trans (e i b)
  have le (x : Node T) (k : x ∈ H) : p ≤ x.base := by
    have g : x.base ∈ insideAt M p := m.proj ▸ (mem_image_of_mem Node.base k : x.base ∈ Node.base '' H)
    exact g.2
  obtain ⟨v,z⟩ := r t rfl ht
  have g : (T.valid t).atCond p := by
    apply (T.valid_at ..).mpr
    intro i l hi
    change i ≤ M.height at l
    rcases l.eq_or_lt with rfl|b
    · exact z
    obtain ⟨x,xH,ix⟩ := u.high i b
    exact T.stable _ hi x.data.words _ ∅ finite_empty (fun j a _ =>
      (u.below x xH).2 _ (a.trans ix)) p
      (Value.down _ (le x xH) ((T.valid_at ..).mp x.yes _ ix.le hi))
  have y := ModelOf.opens k (M.packed a.2) (x := pack c x) (c.order.le_refl _) m
  refine ⟨t,g,u.below _ m.start,rfl,v,?_⟩
  intro D b
  obtain ⟨s,⟨n,x,d,l⟩,e⟩ := y.hit D b
  exact ⟨s,n,e,c.order.le_trans _ _ _ (Task.pair_le c g (le _ d) (u.below _ d)) l⟩

end Stages

end
end PaperII.CHSecond
