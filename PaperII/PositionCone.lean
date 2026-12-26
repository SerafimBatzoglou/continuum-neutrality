import PaperII.PositionPower

/-! # Localizing the target and comparing covers -/
noncomputable section
namespace PaperII.Position
open Cardinal Set Continuum Value SmallName Neutral.Adjust
open scoped Classical
variable {P I X Y S J : Type} [Preorder P] {κ μ θ : K} {p q : P}

/-- The cardinal κ has no smaller cover on any refinement of p. -/
def InitialAt (p : P) (κ : K) := ∀ μ < κ, ∀ q ≤ p, ¬ Covers q (Index μ) (Index κ)

/-- Two representative sets have the same cardinality by partial
surjections in both directions. -/
def EqualSize (p : P) (κ μ : K) :=
  Covers p (Index κ) (Index μ) ∧ Covers p (Index μ) (Index κ)

theorem EqualSize.down (e : EqualSize p κ μ) (l : q ≤ p) : EqualSize q κ μ :=
  ⟨e.1.down l,e.2.down l⟩

theorem EqualSize.symm (e : EqualSize p κ μ) : EqualSize p μ κ := ⟨e.2,e.1⟩

theorem EqualSize.trans {ν : K} (e : EqualSize p κ μ) (f : EqualSize p μ ν) : EqualSize p κ ν :=
  ⟨e.1.trans f.1,f.2.trans e.2⟩

theorem chooseInitial (p : P) (ν : K) :
    ∃ q ≤ p, ∃ κ ≤ ν, InitialAt q κ ∧ EqualSize q κ ν := by
  let S := {κ | κ ≤ ν ∧ ∃ q ≤ p, Covers q (Index κ) (Index ν)}
  obtain ⟨κ,⟨l,q,e,c⟩,least⟩ := wellFounded_lt.has_min S
    ⟨ν,le_rfl,p,le_rfl,old le_rfl⟩
  exact ⟨q,e,κ,l,fun μ d r k h =>
    least μ ⟨d.le.trans l,r,k.trans e,h.trans (c.down k)⟩ d,c,old l⟩

theorem initial_preserved (h : ∀ p : P, InitialAt p κ) : Preparation.Preserved P κ := by
  intro α l p f _ u v
  have n := h p α.card (lt_ord.mp l) p le_rfl
  apply n
  have e : Covers p (Index α.card) α.ToType := cover (by rw [mk_ord_toType,mk_toType])
  exact e.trans ⟨⟨f,u,v⟩⟩

def under (p : P) : Projection (Iic p) P where
  proj a := a.val
  mono _ _ h := h
  lift a b l := ⟨⟨b,l.trans a.property⟩,l,le_rfl⟩

theorem below_closed (cl : ShortClosed κ P) (p : P) : ShortClosed κ (Iic p) := by
  intro i f d
  by_cases h : Nonempty (Iio i)
  · obtain ⟨j⟩ := h
    obtain ⟨q,b⟩ := cl i (fun j => (f j).val) (fun _ _ l => d l)
    exact ⟨⟨q,(b j).trans (f j).property⟩,fun j => b j⟩
  exact ⟨⟨p,le_rfl⟩,fun j => (h ⟨j⟩).elim⟩

def ambient {p : P} (b : Value (Iic p)) : Value P :=
  close (fun q => ∃ h : q ≤ p, b.atCond ⟨q,h⟩)

theorem ambient_iff {p : P} (b : Value (Iic p)) (r : P) (h : r ≤ p) :
    (ambient b).atCond r ↔ b.atCond ⟨r,h⟩ := by
  constructor
  · intro g
    apply b.regular
    intro s e
    obtain ⟨u,l,k,m⟩ := g s.val e
    exact ⟨⟨u,k⟩,l,m⟩
  intro g s e
  exact ⟨s,le_rfl,e.trans h,b.down (show (⟨s,e.trans h⟩ : Iic p) ≤ ⟨r,h⟩ from e) g⟩

theorem covers_iff {r : Iic p} : Covers r I X ↔ Covers r.val I X := by
  refine ⟨?_,fun h => h.pull (under p)⟩
  rintro ⟨G⟩
  refine ⟨⟨fun i x => ambient (G.bit i x),?_,?_⟩⟩
  · intro q l i x y u v
    exact G.single ⟨q,l.trans r.property⟩ l i x y ((ambient_iff ..).mp u) ((ambient_iff ..).mp v)
  intro x
  apply (some_at ..).mpr
  intro q l
  obtain ⟨s,d,i,h⟩ := (some_at ..).mp (G.hits x) ⟨q,l.trans r.property⟩ l
  exact ⟨s.val,d,i,(ambient_iff _ s.val s.property).mpr h⟩

theorem equal_iff {r : Iic p} : EqualSize r κ μ ↔ EqualSize r.val κ μ :=
  and_congr covers_iff covers_iff

theorem powers_below (e : Preparation.Enumerates P κ μ) (p : P) :
    Preparation.Enumerates (Iic p) κ μ := by
  obtain ⟨F,h⟩ := e
  refine ⟨fun i j => BooleanTest.pull (under p) (F i j),?_⟩
  intro g a
  obtain ⟨r,d,i,k⟩ := h (fun j => ambient (g j)) a.val
  refine ⟨⟨r,d.trans a.property⟩,d,i,?_⟩
  intro t s u
  exact (k t s.val u).trans (ambient_iff _ s.val s.property)

theorem keep_below (e : InitialAt p κ) : Preparation.Preserved (Iic p) κ :=
  initial_preserved fun _ μ l q _ h => e μ l q.val q.property (covers_iff.mp h)

theorem below_counts {ν : K} (e : EqualSize p κ ν) (l : κ ≤ ν)
    (d : Covers p (Index ν) (Index ℵ₀ → Index ν)) :
    ∀ q : Iic p, Covers q (Index κ) (Index ℵ₀ → Index κ) := by
  have b : #(Index ℵ₀ → Index κ) ≤ #(Index ℵ₀ → Index ν) := by
    simp only [mk_arrow,lift_id,mk_ord_toType]
    exact power_le_power_right l
  exact fun q => covers_iff.mpr ((e.1.trans (d.trans (cover b))).down q.property)

theorem omegaList (hi : ℵ₀ ≤ θ) (cl : ShortClosed (Order.succ θ) P)
    (D : ∀ p : P, Covers p (Index κ) (Index ℵ₀ → Index κ))
    [OrderTop P] : Neutral.Target.OmegaList P κ := by
  obtain ⟨B⟩ := D ⊤
  let H (i : Index κ) (n : Index ℵ₀) (x : Index κ) :=
    ⨆ g : {g : Index ℵ₀ → Index κ // g n = x}, B.bit i g.val
  refine ⟨_,(mk_ord_toType _).le,H,?_⟩
  intro f p fn
  obtain ⟨r,l,g,e⟩ := Neutral.Adjust.old (Neutral.Adjust.height hi) cl _
    ((mk_ord_toType _).trans_lt (hi.trans_lt (Order.lt_succ _))) _ f p fn.total
  obtain ⟨s,d,i,b⟩ := (some_at ..).mp (B.hits g) r le_top
  refine ⟨s,d.trans l,i,?_⟩
  intro n x q k
  constructor
  · intro h
    obtain ⟨t,m,g',w⟩ := (some_at ..).mp h q le_rfl
    have eq := B.single t le_top i _ _ w (Value.down _ (m.trans k) b)
    have u : g n = x := eq ▸ g'.property
    exact u ▸ Value.down _ (k.trans d) (e n)
  intro y
  have eq := fn.single q (k.trans (d.trans l)) n _ _ (Value.down _ (k.trans d) (e n)) y
  exact BooleanTest.Game.pick_at (⟨g,eq⟩ : {g : Index ℵ₀ → Index κ // g n = x})
    (Value.down _ k b)

end PaperII.Position
end
