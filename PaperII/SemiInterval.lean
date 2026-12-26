import PaperII.SemiBase

/-! # Towers on shorter intervals -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}
variable {J : Type} [LinearOrder J] {M N : J → Model L} {j : J}

theorem Active.interval (c : Active ok K U M j) {k : J} (g : j < k) :
    Active ok K U (fun t : Ico j k => M t.val) ⟨j,le_rfl,g⟩ := by
  have e (i l : Ico j k) : (fun t : Ico j k => M t.val) '' Ico i l =
      M '' Ico i.val l.val := by
    ext
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.val,⟨m.1,m.2⟩,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,i.property.1.trans m.1,m.2.trans l.property.2⟩,⟨m.1,m.2⟩,rfl⟩
  have a (i : Ico j k) : (fun t : Ico j k => M t.val) '' Ici i =
      M '' Ico i.val k := by
    ext
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.val,⟨m,x.property.2⟩,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,i.property.1.trans m.1,m.2⟩,m.1,rfl⟩
  refine ⟨fun i _ => c.good i i.property.1,fun i _ => c.count i i.property.1,
    fun i _ => c.sub i i.property.1,fun i l _ h => c.mono i l i.property.1 h,?_,?_⟩
  · intro i l u _ h y
    rw [e]
    exact c.before i l u i.property.1 h y
  intro i _
  rw [a]
  have v := (c.known i i.property.1).2
  exact ⟨v k i.property.2.le,fun l y => by rw [e]; exact v l y⟩

theorem assemble (cond :
    ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J],
      Earlier W T B ok K U J → ∀ M : J → Model L, ∀ j, Result W T B ok K U M j) :
    All W T B ok K U := by
  have induction_step (o : Ordinal.{0}) :
      ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J],
      Ordinal.type (α := J) LT.lt = o → ∀ M : J → Model L, ∀ j, Result W T B ok K U M j := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro J _ _ _ ho
      apply cond
      intro M i j l c b A a low ab p hp r h
      have v := c.interval l
      have t := ih _ ((shorter i j).trans_eq ho) rfl _ _ v b A a low ab p hp r
        ⟨h.1,h.2.1,fun k _ => h.2.2 k k.property.1⟩
      have e : (fun k : Ico i j => M k.val) '' Ici (⟨i,le_rfl,l⟩ : Ico i j) = M '' Ico i j := by
        ext
        exact ⟨by rintro ⟨k,_,rfl⟩; exact ⟨_,k.property,rfl⟩,
          by rintro ⟨k,g,rfl⟩; exact ⟨⟨k,g⟩,g.1,rfl⟩⟩
      rw [e] at t
      exact t.loose
  exact fun _ _ _ _ _ _ => induction_step _ rfl _ _

theorem Base.piece (f : Base W T D ok K U) (ih : Earlier W T B ok K U J)
    (c : Active ok K U M j) (b : Lower B) (d : B ⊆ D) (hb : B ∈ spans (M j))
    (ha : A ∈ spans (M j)) (a : Lower A) (ab : A ⊆ B)
    (hp : p ∈ plans (M j)) (g : ordinary W U A r) (l : Le W A r p)
    (t : ∀ i ≥ j, Fixed W (M i) A r) {k} (jk : j < k) :
    ∃ q ∈ plans (M k), Agree A p q ∧ Over W T (M '' Ico j k) B p (paste A r q) := by
  have n := c.mono j k le_rfl jk.le
  apply f.reflect _ (c.good _ jk.le) _ (c.before _ _ _ le_rfl jk.le le_rfl)
    _ (n ha) _ (n hb) a b ab d _ (n hp) _ (t _ jk.le)
  exact ih _ _ _ jk c hb _ ha a ab _ hp r
    ⟨g,l,fun i o => f.via _ (c.good _ o) _ _ (t i o).master⟩

theorem Base.last (f : Base W T D ok K U) [Countable J] (ih : Earlier W T B ok K U J)
    (b : Lower B) (d : B ⊆ D) (k : J) (top : ∀ i, i ≤ k) :
    Result W T B ok K U M j := by
  intro c hb A ha a ab p hp r h
  apply f.advance c b d hb ha a ab hp h
  intro t N v g
  have m := v.active
  have n := (v.grows j le_rfl).1
  have o := m.mono j k le_rfl (top _)
  have v' : ∃ q ∈ plans (N k), Agree A p q ∧ Over W T (N '' Ico j k) B p (paste A t q) := by
    rcases lt_or_eq_of_le (top j) with y|y
    · exact f.piece ih m b d (n hb) (n ha) a ab (n hp) g.1 g.2.1 v.fixed y
    subst k
    refine ⟨p,n hp,fun _ _ => rfl,paste_le (fun i w => f.cd.valid i (d w)) a b g.2.1,?_⟩
    simp
  obtain ⟨q,y,e,l,s⟩ := v'
  obtain ⟨w,u,mast,below⟩ := f.alone _ (m.good _ (top _)) _ (o (n ha)) _ (o (n hb))
    a b ab d _ y _ (v.fixed _ (top _)) (g.2.1.trans (e.le _ a))
  have cmp := f.cd.paste d a b (u.symm.le _ a) below
  refine ⟨t,Le.self _ _ _,w,u,cmp.trans l,?_⟩
  rintro _ ⟨i,h,rfl⟩
  rcases lt_or_eq_of_le (top i) with r|rfl
  · exact f.down (s _ ⟨i,⟨h,r⟩,rfl⟩) cmp
  exact f.via _ (m.good _ (top _)) _ _ mast

theorem Base.succ (f : Base W T D ok K U) (d : Iic i ⊆ D)
    (ih : All W T (Iio i) ok K U) : All W T (Iic i) ok K U := by
  intro J _ _ _ M j g hb A ha a ab p hp r h
  by_cases k : i ∈ A
  · have l : Iic i ⊆ A := by
      intro v m
      rcases lt_or_eq_of_le (show v ≤ i from m) with t|rfl
      · exact a _ k t
      exact k
    rw [Subset.antisymm l ab]
    refine ⟨r,fun _ _ => rfl,⟨h.2.1,?_⟩,h.1,fun _ e z => (z e).elim⟩
    rintro _ ⟨v,m,rfl⟩
    exact h.2.2 v m
  have l := before_missing a k
  have c := f.cl _ (g.good j le_rfl)
  have y := c.greatest _ hb
  have b := c.known _ y
  obtain ⟨s,u,⟨t,w⟩,o,z⟩ := ih M j g b A ha a l p hp r h
  have hit : Full W T U (M '' Ici j) (Iio i) (Iic i) p s := by
    refine f.advance g (lower_ic i) d hb b (lower_io i) Iio_subset_Iic_self hp
      ⟨o,t,fun n m => w _ ⟨n,m,rfl⟩⟩ ?_
    intro v N x e
    have n := (x.grows j le_rfl).1
    exact f.one i (d (le_refl i)) N j x.active (n y) p (n hp) v e.2.1 x.fixed
  obtain ⟨q,e,s',o',z'⟩ := hit
  refine ⟨q,fun j m => (u j m).trans (e _ (l m)),s',o',?_⟩
  intro j m n x
  by_cases k : j ∈ Iio i
  · exact (e j k).symm.trans (z j k n x)
  exact z' j m k x

end Outer

end
end PaperII.Towers
