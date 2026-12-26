import PaperII.PositionRead

/-! # Coverage by a partial map on a cone -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

theorem Covers.down (h : Covers p X Y) (l : q ≤ p) : Covers q X Y := by
  obtain ⟨G⟩ := h
  exact ⟨⟨G.bit,fun _ d => G.single _ (d.trans l),fun y => Value.down _ l (G.hits y)⟩⟩

theorem Covers.pull {R : Type} [Preorder R] (π : Projection R P) {r : R}
    (h : Covers (π.proj r) X Y) : Covers r X Y := by
  obtain ⟨G⟩ := h
  refine ⟨⟨fun i y => BooleanTest.pull π (G.bit i y),fun _ l => G.single _ (π.mono l),?_⟩⟩
  intro y
  rw [← BooleanTest.pull_join]
  exact G.hits _

theorem Covers.trans (a : Covers p I X) (b : Covers p X Y) : Covers p I Y := by
  obtain ⟨G⟩ := a
  obtain ⟨H⟩ := b
  refine ⟨⟨fun i y => ⨆ x, G.bit i x ⊓ H.bit x y,?_,?_⟩⟩
  · intro q l i y z u v
    obtain ⟨r,d,x,bx,w⟩ := (some_at ..).mp u q le_rfl
    obtain ⟨s,e,t,bt,m⟩ := (some_at ..).mp v r d
    have sp := e.trans (d.trans l)
    obtain rfl := G.single s sp i x t (Value.down _ e bx) bt
    exact H.single s sp x y z (Value.down _ e w) m
  intro y
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,x,w⟩ := (some_at ..).mp (H.hits y) q l
  obtain ⟨s,e,i,b⟩ := (some_at ..).mp (G.hits x) r (d.trans l)
  exact ⟨s,e.trans d,i,BooleanTest.Game.pick_at x ⟨b,Value.down _ e w⟩⟩

theorem cover {p : P} (l : #Y ≤ #X) : Covers p X Y := by
  obtain ⟨u⟩ := (le_def _ _).mp l
  refine ⟨⟨fun x y => Value.const _ (u y = x),?_,?_⟩⟩
  · exact fun _ _ _ _ _ a b => u.injective (Eq.trans a (Eq.symm b))
  exact fun y => BooleanTest.Game.pick_at (u y) rfl

theorem old {p : P} (l : κ ≤ μ) : Covers p (Index μ) (Index κ) :=
  cover ((mk_ord_toType _).le.trans (l.trans_eq (mk_ord_toType _).symm))

theorem Cover.totalize (G : Cover p X Y) (d : Y) :
    ∃ f : X → Y → Value P,
      (∀ i, (⨆ y, f i y).atCond p) ∧
      (∀ q ≤ p, ∀ i y z, (f i y).atCond q → (f i z).atCond q → y = z) ∧
      ∀ y, (⨆ i, f i y).atCond p := by
  let m (i : X) := ⨆ y, G.bit i y
  let f (i : X) (y : Y) := G.bit i y ⊔ (m i)ᶜ ⊓ Value.const P (y = d)
  refine ⟨f,?_,?_,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,e,h|h⟩ := casesAt (m i) q
    · obtain ⟨s,g,y,v⟩ := (some_at ..).mp h r le_rfl
      exact ⟨s,g.trans e,y,le_sup_left (b := (m i)ᶜ ⊓ Value.const P (y = d)) _ v⟩
    · exact ⟨r,e,d,le_sup_right (a := G.bit i d) _ ⟨h,rfl⟩⟩
  · intro q l i y z a b
    obtain ⟨r,e,u⟩ := a q le_rfl
    obtain ⟨s,n,w⟩ := b r e
    rcases u with u|u <;> rcases w with w|w
    · exact G.single s (n.trans (e.trans l)) i y z (Value.down _ n u) w
    · exact (w.1 s le_rfl (BooleanTest.Game.pick_at y (Value.down _ n u))).elim
    · exact (u.1 s n (BooleanTest.Game.pick_at z w)).elim
    · exact Eq.trans u.2 (Eq.symm w.2)
  intro y
  exact (iSup_mono (fun i => show G.bit i y ≤ f i y from le_sup_left)) p (G.hits y)

namespace Plan
variable [LinearOrder J] [WellFoundedLT J] (L : Plan θ J)

def seen (i : J) (b : Index (L.goal i)) (x : Label (Prefix L.A i) (L.base i))
    (p : L.Whole) :=
  ((L.decode i (p i)).bit b x).atCond (L.first i p)

theorem seen_down (i : J) (b : Index (L.goal i)) (x : Label (Prefix L.A i) (L.base i))
    {p q : L.Whole} (l : q ≤ p) (h : L.seen i b x p) : L.seen i b x q :=
  L.le_row l i _ le_rfl b x (Value.down _ (L.le_first l i) h)

def gen (i : J) (b : Index (L.goal i)) (x : Label (Prefix L.A i) (L.base i)) :=
  close (L.seen i b x)

theorem gen_single (i : J) (b : Index (L.goal i)) (x y : Label (Prefix L.A i) (L.base i))
    (p : L.Whole) (h : (L.gen i b x).atCond p) (k : (L.gen i b y).atCond p) : x = y := by
  obtain ⟨q,l,a⟩ := h p le_rfl
  obtain ⟨r,d,bx⟩ := k q l
  exact (L.decode i (r i)).single _ b x y (L.seen_down i b x d a) bx

theorem hit (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole)
    (e : X ↪ Index (L.goal i)) (h : ¬ Covers p (Index (L.base i)) X)
    (x : Label (Prefix L.A i) (L.base i)) :
    ∃ q ≤ p, ∃ y, (L.gen i (e y) x).atCond q := by
  obtain ⟨a,l,y,m⟩ := (L.decode i (p i)).fresh e
    (p := L.first i p) (fun w => h (w.pull (L.proj i)))
  obtain ⟨B,w,b⟩ := Map.add (hi.trans (L.start i)) (L.decode i (p i)) (e y) x m
  obtain ⟨z,uz⟩ := L.encode i (L.prior i) B
  change L.decode i z = B at uz
  let r := L.replace i p a
  let q := Function.update r i z
  have eq : L.first i q = a := by
    rw [← L.replace_first i p a]
    funext j d
    exact Function.update_of_ne d.ne ..
  have qi : q i = z := Function.update_self ..
  have qr : q ≤ r := by
    intro j
    by_cases g : j = i
    · subst j
      change Map.Refines (L.first i q) (L.decode i (q i)) (L.decode i (r i))
      rw [eq,qi,uz,show r i = p i from dite_eq_right (lt_irrefl i)]
      exact w
    rw [show q j = r j from Function.update_of_ne g ..]
    exact (L.full.atStage _ _).le_refl _
  refine ⟨q,qr.trans (L.replace_le i p a l),y,?_⟩
  have u : L.seen i (e y) x q := by
    unfold seen
    rwa [qi,uz,eq]
  exact fun r d => ⟨r,le_rfl,L.seen_down i _ _ d u⟩

theorem noGap (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole)
    (e : X ↪ Index (L.goal i)) (h : ∀ q ≤ p, ¬ Covers q (Index (L.base i)) X) :
    Covers p X (Index (L.goal i)) := by
  refine ⟨⟨fun a b => L.gen i (e a) (.inl b),?_,?_⟩⟩
  · exact fun q _ a b c f g => Sum.inl.inj (L.gen_single i _ _ _ q f g)
  intro b
  exact (some_at ..).mpr fun q l => L.hit hi i q e (h q l) (.inl b)

theorem coversLabels (hi : ℵ₀ ≤ θ) (i : J) (p : L.Whole) :
    Covers p (Index (L.goal i)) (Label (Prefix L.A i) (L.base i)) := by
  refine ⟨⟨L.gen i,fun q _ a b c => L.gen_single i a b c q,?_⟩⟩
  intro z
  exact (some_at ..).mpr fun q _ => L.hit hi i q (Function.Embedding.refl _) (L.strict hi i q) z

/-- All subsets, including those with genuinely new bit patterns from
the prefix, are enumerated by the next representative set. -/
theorem powers (hi : ℵ₀ ≤ θ) (i : J) :
    Preparation.Enumerates L.Whole (L.base i) (L.goal i) := by
  let B (b : Index (L.goal i)) (k : Index (L.base i)) := close fun p =>
    ∃ Z, (L.gen i b (.inr Z)).atCond p ∧ (k,L.first i p) ∈ Z
  refine ⟨B,?_⟩
  intro f p
  obtain ⟨r,l,Z,h⟩ := L.readBits hi i p f
  obtain ⟨q,d,b,m⟩ := L.hit hi i r (Function.Embedding.refl _) (L.strict hi i r) (.inr Z)
  refine ⟨q,d.trans l,b,?_⟩
  intro k s e
  constructor
  · intro g
    apply Value.regular
    intro t v
    obtain ⟨u,w,Y,n,o⟩ := g t v
    have uq := w.trans (v.trans e)
    have same : Y = Z := Sum.inr.inj (L.gen_single i b _ _ _ n (Value.down _ uq m))
    exact ⟨u,w,(h k u (uq.trans d)).mpr (same ▸ o)⟩
  intro g t v
  exact ⟨t,le_rfl,Z,Value.down _ (v.trans e) m,
    (h k t (v.trans (e.trans d))).mp (Value.down _ v g)⟩

end Plan

end PaperII.Position
end
