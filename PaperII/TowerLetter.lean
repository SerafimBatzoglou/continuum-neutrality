import PaperII.TowerMoves

/-! # One uniform letter for a tower of ordinary master conditions -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

variable {P X E : Type} [Preorder P] {H : Mix.System P X}

theorem universal (c : Mix.Coding H E) (U : P → Prop) (D : P → Option E → Prop)
    (down : ∀ {t u a b}, c.order.le (t,a) (u,b) → D u b → D t a)
    (dense : ∀ t, U t → ∃ u ≤ t, ∃ b, D u b) :
    ∃ a, ∀ t, U t → ∃ u ≤ t, D u a := by
  obtain ⟨T,s,h,m⟩ := antichain {u | ∃ b, D u b}
  choose f hf using (show ∀ t : T, ∃ b, D t.val b from fun t => s t.property)
  obtain ⟨a,k⟩ := combine c T h f
  refine ⟨a,?_⟩
  intro t l
  obtain ⟨u,g,b,e⟩ := dense t l
  obtain ⟨r,w,v,o,j⟩ := m u ⟨b,e⟩
  exact ⟨v,o.trans g,down (c.law.same j _) (down (k ⟨r,w⟩) (hf ⟨r,w⟩))⟩

theorem one_letter (c : Mix.Coding H E) {J : Type}
    (M : J → Set (Tag P (P × Option E))) (x : P × Option E)
    (h : ∀ r, r ≤ x.1 → (∀ j, generic (inferInstance : Preorder P) (M j) r) →
      ∃ s ≤ r, ∃ a, c.order.le (s,a) x ∧ ∀ j, lifted c.order (M j) (s,a)) :
    ∃ a, ∀ r, r ≤ x.1 → (∀ j, generic (inferInstance : Preorder P) (M j) r) →
      c.order.le (r,a) x ∧ ∀ j, lifted c.order (M j) (r,a) := by
  let U (r : P) := r ≤ x.1 ∧ ∀ j, generic (inferInstance : Preorder P) (M j) r
  let D (t : P) (b : Option E) := c.order.le (t,b) x ∧ ∀ j, lifted c.order (M j) (t,b)
  have down : ∀ {t u a b}, c.order.le (t,a) (u,b) → D u b → D t a :=
    fun l k => ⟨c.order.le_trans _ _ _ l k.1,fun j => Generic.below (k.2 j) l⟩
  obtain ⟨a,w⟩ := universal c U D down (fun t k => h t k.1 k.2)
  refine ⟨a,?_⟩
  intro r l g
  have d (u : P) (k : u ≤ r) := w u ⟨k.trans l,fun j => Generic.below (g j) k⟩
  refine ⟨⟨l,?_⟩,fun j => generic_of_dense c _ _ ?_⟩
  · intro u b y z m n
    apply Value.regular
    intro t s
    obtain ⟨v,e,k,_⟩ := d t (s.trans b)
    exact ⟨v,e,k.2 _ le_rfl _ _ (Value.down _ (e.trans s) m) (Value.down _ (e.trans s) n)⟩
  intro t k
  obtain ⟨v,e,_,f⟩ := d t k
  exact ⟨v,e,f j⟩

def ordinary (W : Run L) : MasterTest L := fun m A p => Master W A (plans m) (groups m) p

theorem ordinary_down : Down W (ordinary W) := fun _ _ _ _ t l => Master.below t l

theorem ordinary_step (cd : Coded W D) (m : i ∈ D)
    (h : TowerStep (W.before i) (W i)) : Coordinate W (ordinary W) i := by
  obtain ⟨ok,k,o,b,g⟩ := h
  let f := fun m : Model L => entries m i
  let K : Knows (Cell L) := fun a m => k (f '' a) (f m)
  have s := (pull_rule (li i) o).and (linked i)
  refine ⟨_,K,s,fun a c => pull_rule (li i) (b _ (c.image f)),?_⟩
  intro J _ _ _ _ M z p l
  have a : Chain ok k (f ∘ M) :=
    z.pull (fun _ _ e _ r => e r) (fun _ x => x.preimage (li i))
      (fun n => (z.good n).1) (fun _ _ h => h)
  have t := g _ a _ ((z.good ⊥).2.view p l)
  obtain ⟨X,H,c,e⟩ := cd i m
  let _ := W.before i
  rw [e] at t
  obtain ⟨u,y⟩ := one_letter c (f ∘ M) (p.view i) t
  obtain ⟨q,w⟩ := view_onto (L := L) (i := i) (p.cut i,u)
  refine ⟨q,?_⟩
  intro r master le
  have j := y (r.cut i) le.cut (fun j =>
    before_generic (z.good j).2 (master (M j) (mem_range_self j)))
  refine ⟨?_,(at_step (cd.valid i m)).mpr ?_⟩
  · rintro _ ⟨n,rfl⟩
    apply after_master (z.good n).2 (cd.valid i m)
    rw [paste_view,show q.val i = u from congrArg Prod.snd w,e]
    exact j.2 n
  rw [paste_view,show q.val i = u from congrArg Prod.snd w,e]
  exact j.1

theorem solo_lift (cd : Coded W D) (m : i ∈ D)
    (h : TowerStep (W.before i) (W i)) : Lift (W.before i) (W i) := by
  obtain ⟨ok,k,o,b,g⟩ := h
  obtain ⟨X,H,c,e⟩ := cd i m
  let _ := W.before i
  rw [e] at g ⊢
  refine (o.and ((b _ countable_empty).and (Often.all fun _ c => c))).mono ?_
  rintro U ⟨a,y,f⟩ p d x r l
  let M := fun _ : Fin 1 => U
  have h : Chain ok k M := by
    refine ⟨fun _ => a,fun _ => f,fun _ _ _ => Subset.rfl,?_⟩
    intro i j _ _ _
    rw [Subsingleton.elim i j,Ico_self,image_empty]
    exact y
  obtain ⟨u,w⟩ := one_letter c M x (g M h x r)
  have t := w p l (fun _ => d)
  exact ⟨u,t.1,t.2 0⟩

theorem solo_add (cd : Coded W D)
    (h : ∀ i ∈ D, TowerStep (W.before i) (W i)) :
    Often fun m : Model L => ∀ i ∈ D, i ∈ times m → Add W (plans m) (groups m) i := by
  have l (i : Stage θ) :
      Often fun m : Model L => i ∈ D → Add W (plans m) (groups m) i := by
    by_cases k : i ∈ D
    · obtain ⟨_,_,c,e⟩ := cd i k
      exact ((linked i).and (pull_rule (li i) (solo_lift cd k (h i k)))).mono
        fun _ ⟨d,o⟩ _ => adjoin c e d o
    exact Often.all fun _ _ u => (k u).elim
  exact (visit ti l).mono fun _ r i k m => r i m k

end
end PaperII.Towers
