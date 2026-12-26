import PaperII.ProductDomain

/-! # Removing the closed coordinate from small names

At each branching reduce all the closed-coordinate labels at once.
Keep precisely the edges that are now active. Child names may already
have been reduced on different larger cones. -/
namespace PaperII.Product
open Cardinal Continuum Preparation Set SmallName Neutral.Long
noncomputable section
open scoped Classical
variable {θ : Cardinal.{0}} {Y R : Type} [Preorder Y] [Preorder R]

def extend (R : Type) [Preorder R] {u : Y} (top : ∀ y, y ≤ u) : Extension R (Y × R) where
  send r := (u,r)
  proj := Prod.snd
  mono _ _ h := h.2
  lift p r h := ⟨(p.1,r),⟨le_rfl,h⟩,rfl⟩
  le _ _ := ⟨fun h => h.2, fun h => ⟨top _,h⟩⟩

theorem reduce (reg : RegularHeight θ) (cl : ShortClosed (Order.succ θ) Y)
    {u : Y} (top : ∀ y, y ≤ u) {x : SmallName θ (Y × R)} (nx : Narrow x) (y : Y) :
    ∃ z ≤ y, ∃ w : SmallName θ R, Narrow w ∧
      ∀ p : Y × R, p.1 ≤ z → same x (w.map (extend R top).send) p := by
  induction x generalizing y with
  | node I h a x ih =>
    rw [Narrow] at nx
    let D (i : I) (z : Y) := (z ≤ (a i).1 ∨ ¬ Compatible z (a i).1) ∧
      ∃ w : SmallName θ R, Narrow w ∧ ∀ p : Y × R, p.1 ≤ z →
        same (x i) (w.map (extend R top).send) p
    have dense (i q) (_ : q ≤ y) : ∃ r ≤ q, D i r := by
      obtain ⟨r,k,w,t,g⟩ := ih i (nx.2 i) q
      by_cases h : Compatible r (a i).1
      · obtain ⟨s,l,m⟩ := h
        exact ⟨s,l.trans k,.inl m,w,t,fun p b => g p (b.trans l)⟩
      exact ⟨r,k,.inr h,w,t,g⟩
    have down (i q r) (l : r ≤ q) : D i q → D i r := by
      rintro ⟨d,w,t,g⟩
      refine ⟨?_,w,t,fun p b => g p (b.trans l)⟩
      exact d.imp (fun h => l.trans h) fun h ⟨s,b,c⟩ => h ⟨s,b.trans l,c⟩
    obtain ⟨z,k,j⟩ := Batch.together (Neutral.Adjust.height reg.unct.le) cl
      (nx.1.trans (Order.lt_succ _)) y D dense down
    choose w t g using fun i => (j i).2
    let A := {i | z ≤ (a i).1}
    have sm : #A < θ := (mk_set_le _).trans_lt nx.1
    refine ⟨z,k,.node A sm.le (fun i => (a i.val).2) (fun i => w i.val),
      ⟨sm,fun i => t i.val⟩,?_⟩
    intro p d
    rw [SmallName.map,same]
    constructor
    · intro i q l b r v
      have e := (j i).1.resolve_right (fun no => no ⟨q.1,l.1.trans d,b.1⟩)
      exact ⟨r,le_rfl,⟨i,e⟩,⟨top _,v.2.trans b.2⟩,g i r (v.1.trans (l.1.trans d))⟩
    · intro i q l b r v
      have hr := v.1.trans (l.1.trans d)
      exact ⟨r,le_rfl,i.val,⟨hr.trans i.property,v.2.trans b.2⟩,g i.val r hr⟩

open Moore Neutral Ordinal Value SmallName.Internal
open scoped Flypitch bSet
variable [Nonempty Y] [Nonempty R]

theorem on_cone (big : ℵ₁ < θ) (p : R) (β : Ordinal.{0}) (h : β ≤ ω₁) :
    ∀ q ≤ p, ((ordName big p β h).interpretation =ᴮ SmallName.ground R β).atCond q := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro q l
    rw [ordName,interpretation,ground_eq,family,bSet.bv_eq,inf_at,all_at,all_at]
    constructor
    · intro i
      apply (joint_at ..).mpr
      intro r _ b
      rw [some_at]
      exact fun s k => ⟨s,le_rfl,i,True.intro,ih _ i.toOrd.property _ _ (k.trans b)⟩
    · intro i
      apply (imp_at ..).mpr
      intro r k _
      apply (exists_at (fun _ : β.ToType => p)
        (fun j => ((ordName big p j.toOrd.val (j.toOrd.property.le.trans h)).interpretation =ᴮ
          below R β i)) r).mpr
      exact fun s a => ⟨s,le_rfl,i,a.trans (k.trans l),ih _ i.toOrd.property _ _ (a.trans (k.trans l))⟩

omit [Nonempty R] in
theorem finite_dense {I : Type} [Fintype I] (D : I → R → Prop)
    (d : ∀ i p, ∃ q ≤ p, D i q)
    (mono : ∀ i p q, q ≤ p → D i p → D i q) (p : R) : ∃ q ≤ p, ∀ i, D i q := by
  suffices ∀ s : Finset I, ∃ q ≤ p, ∀ i ∈ s, D i q by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨q,l,a⟩ := ih
    obtain ⟨r,k,b⟩ := d i q
    refine ⟨r,k.trans l,?_⟩
    intro j m
    rcases Finset.mem_insert.mp m with rfl | e
    · exact b
    exact mono _ _ _ k (a j e)

theorem tuple_names {I : Type} [Fintype I] {p : R} (x : I → Obj R)
    (big : ℵ₁ < θ) (cap : ShortSelection θ R) (m : ∀ i, (PsiBool.inside (x i)).atCond p) :
    ∃ q ≤ p, ∃ w : I → SmallName θ R, ∀ i, Narrow (w i) ∧
      (x i =ᴮ (w i).interpretation).atCond q := by
  let D (i : I) (q : R) := (¬ Compatible q p) ∨ ∃ t : SmallName θ R, Narrow t ∧
    (x i =ᴮ t.interpretation).atCond q
  have dense (i r) : ∃ q ≤ r, D i q := by
    by_cases l : Compatible r p
    · obtain ⟨u,a,b⟩ := l
      obtain ⟨q,k,t,n,v⟩ := compress_inside big cap (Value.down _ b (m i))
      exact ⟨q,k.trans a,.inr ⟨t,n,v⟩⟩
    exact ⟨r,le_rfl,.inl l⟩
  obtain ⟨q,l,g⟩ := finite_dense D dense (by
    rintro i r q k (a|⟨t,n,v⟩)
    · exact .inl fun ⟨s,e,f⟩ => a ⟨s,e.trans k,f⟩
    exact .inr ⟨t,n,Value.down _ k v⟩) p
  choose w good using fun i => (g i).resolve_left (fun no => no ⟨q,le_rfl,l⟩)
  exact ⟨q,l,w,good⟩

/-- The complete projection to R reflects all the universal inputs of
the sentence locally. Bounded matrix truth transfers by the extension
lemma, using the actual ordinal that interprets the language constant. -/
theorem transfer (h : θ.IsInaccessible) (cl : ShortClosed (Order.succ θ) Y)
    {u : Y} (top : ∀ y, y ≤ u) (o : CHDom.Frame R θ)
    (s : Iteration.SecondUncountable (Y × R) θ)
    {a : Logic.Claim} (works : Boolean.Forces R a) : Boolean.Forces (Y × R) a := by
  have reg : RegularHeight θ := ⟨h.isRegular,h.aleph0_lt⟩
  have cap : ShortSelection θ (Y × R) := collect reg cl o.chain
  have old : ShortSelection θ R := fun size => Neutral.Long.select h.isRegular o.chain size
  have big := o.second.larger
  let π := extend R top
  apply (force_iff s cap).mpr
  intro x p m
  obtain ⟨q,l,c,g⟩ := tuple_names x big cap m
  let D (i : Option a.U) (z : Y) := ∃ w : SmallName θ R, Narrow w ∧
    ∀ r : Y × R, r.1 ≤ z → same (c i) (w.map π.send) r
  obtain ⟨z,k,j⟩ := finite_dense D (fun i y => reduce reg cl top (g i).1 y) (by
    rintro i y z b ⟨w,n,t⟩
    exact ⟨w,n,fun p e => t p (e.trans b)⟩) q.1
  choose w nw eq using j
  obtain ⟨r,t,e,v,f⟩ := (CHDom.force_iff o).mp works (interpretation ∘ w)
    q.2 (fun i => (nw i).inside h o.second _)
  obtain ⟨b,d,y,ny⟩ := tuple_names e big old v
  let L := Neutral.Long.layout big a b w y
  have yes : SmallName.check a.sentence.matrix L b := by
    apply (check_value ..).mp
    apply truth_subst _ (Value.down _ d f)
    rintro (_|(_|i))
    · exact eq_flip (on_cone big b ω₁ le_rfl _ le_rfl)
    · exact eq_refl _ _
    exact (ny i).2
  have sub : (z,b) ≤ q := ⟨k,d.trans t⟩
  refine ⟨(z,b),sub.trans l,interpretation ∘ SmallName.map π.send ∘ y,
    fun i => ((ny i).1.map _).inside h s _,?_⟩
  have good := (π.check_iff a.sentence.matrix L (z,b)).mpr yes
  apply truth_subst _ ((check_value ..).mpr good)
  rintro (_|(i|_))
  · change ((SmallName.map π.send (ordName big b ω₁ le_rfl)).interpretation =ᴮ
      SmallName.ground (Y × R) ω₁).atCond (z,b)
    rw [ord_map]
    exact on_cone _ _ _ _ _ ⟨top _,le_rfl⟩
  · exact eq_flip (eq_trans (Value.down _ sub (g i).2) ((same_value ..).mpr (eq i _ le_rfl)))
  exact eq_refl _ _

end
end PaperII.Product
