import Moore.Branches

/-!
# Branch preservation by a square-ccc forcing

Smaller conditions are stronger. The relation `D p x` records a decision
that the node of the putative branch at height `T.ht x` is `x`.
We use only density and coherence of such decisions. In particular the
combinatorial theorem does not require a forcing theorem as an axiom.
-/

namespace Moore.Square

open Moore.Branches Set

variable {P : Type*} [Preorder P] {X : Type} {T : Tree X}

def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

def PairCompatible (u v : P × P) : Prop :=
  Compatible u.1 v.1 ∧ Compatible u.2 v.2

def SquareCCC (P : Type*) [Preorder P] : Prop :=
  ∀ S : Set (P × P), (∀ u ∈ S, ∀ v ∈ S, PairCompatible u v → u = v) → S.Countable

theorem Compatible.symm {p q : P} (h : Compatible p q) : Compatible q p := by
  obtain ⟨r,hr,hr'⟩ := h
  exact ⟨r,hr',hr⟩

theorem PairCompatible.symm {u v : P × P} (h : PairCompatible u v) :
    PairCompatible v u := ⟨h.1.symm, h.2.symm⟩

/-- Closure points thin a family with incompatibility above a variable
threshold to an antichain of size ℵ₁. -/
theorem no_interval_family (cc : SquareCCC P) (g : Level → Level) (f : Level → P × P)
    (h : ∀ i j, g i < j → ¬ PairCompatible (f i) (f j)) : False := by
  let S := {i : Level | ∀ k < i, g k < i}
  have uniq : ∀ i ∈ S, ∀ j ∈ S, PairCompatible (f i) (f j) → i = j := by
    intro i hi j hj hc
    rcases lt_trichotomy i j with l|e|l
    · exact (h i j (hj i l) hc).elim
    · exact e
    · exact (h j i (hi j l) hc.symm).elim
  have hc : (f '' S).Countable := by
    apply cc
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hcomp
    exact congrArg f (uniq i hi j hj hcomp)
  have inj : InjOn f S := by
    intro i hi j hj he
    apply uniq i hi j hj
    rw [he]
    exact ⟨⟨_,le_rfl,le_rfl⟩,⟨_,le_rfl,le_rfl⟩⟩
  have hs : S.Countable := (mapsTo_image f S).countable_of_injOn inj hc
  obtain ⟨δ,hδ,hfix⟩ := closure_point g hs
  exact lt_irrefl δ (hδ δ hfix)

structure BranchDecisions (T : Tree X) (p₀ : P) (D : P → X → Prop) : Prop where
  dense : ∀ p, p ≤ p₀ → ∀ i, ∃ q, q ≤ p ∧ ∃ x, D q x ∧ T.ht x = i
  coherent : ∀ {p q x y}, p ≤ p₀ → q ≤ p₀ → Compatible p q →
    D p x → D q y → T.ht x ≤ T.ht y → T.rel x y

def Determines (T : Tree X) (D : P → X → Prop) (q : P) (B : Branch T) : Prop :=
  ∀ r, r ≤ q → ∀ x, D r x → B.node (T.ht x) = x

variable {p₀ : P} {D : P → X → Prop}

/-- If all possible decisions below a condition agree level by level,
they form a single ground branch. -/
theorem determines_of_unique (hd : BranchDecisions T p₀ D) {q : P} (hq : q ≤ p₀)
    (hu : ∀ r ≤ q, ∀ s ≤ q, ∀ x y, D r x → D s y → T.ht x = T.ht y → x = y) :
    ∃ B : Branch T, Determines T D q B := by
  classical
  choose a ha b hb ht using hd.dense q hq
  have ch : ∀ ⦃i j⦄, i ≤ j → T.rel (b i) (b j) := by
    intro i j h
    obtain ⟨r,hr,y,hy,he⟩ := hd.dense (a i) ((ha i).trans hq) j
    have eq := hu (a j) (ha j) r (hr.trans (ha i)) _ _ (hb j) hy ((ht j).trans he.symm)
    rw [eq]
    exact hd.coherent ((ha i).trans hq) (hr.trans ((ha i).trans hq))
      ⟨r,hr,le_rfl⟩ (hb i) hy (by rw [ht, he]; exact h)
  refine ⟨⟨b,ht,fun h => ch h⟩, ?_⟩
  intro r hr x hx
  exact hu _ (ha (T.ht x)) r hr _ x (hb _) hx (ht _)

/-- Every condition extends to one below which all branch decisions
lie on one ground branch. The argument works for trees of arbitrary width. -/
theorem determines_dense (cc : SquareCCC P) (hd : BranchDecisions T p₀ D)
    (p : P) (hp : p ≤ p₀) : ∃ q ≤ p, ∃ B : Branch T, Determines T D q B := by
  classical
  by_contra hn
  have split : ∀ q ≤ p, ∃ a, a ≤ q ∧ ∃ b, b ≤ q ∧
      ∃ y z, D a y ∧ D b z ∧ T.ht y = T.ht z ∧ y ≠ z := by
    intro q hq
    by_contra! nonsplit
    exact hn ⟨q,hq,determines_of_unique hd (hq.trans hp) nonsplit⟩
  choose q hq x dx hx using hd.dense p hp
  choose a ha b hb y z dy dz he hne using fun i => split (q i) (hq i)
  apply no_interval_family cc (fun i => T.ht (y i)) (fun i => (a i,b i))
  intro i j hij hc
  obtain ⟨u, hui, huj⟩ := hc.1
  obtain ⟨v, hvi, hvj⟩ := hc.2
  have h₁ := hd.coherent ((ha i).trans ((hq i).trans hp)) ((hq j).trans hp)
    ⟨u,hui,huj.trans (ha j)⟩ (dy i) (dx j) (by rw [hx]; exact hij.le)
  have h₂ := hd.coherent ((hb i).trans ((hq i).trans hp)) ((hq j).trans hp)
    ⟨v,hvi,hvj.trans (hb j)⟩ (dz i) (dx j) (by rw [hx, ← he]; exact hij.le)
  exact hne i (T.unique h₁ h₂ (he i))

/-- A decision relation closed under dense truth, e.g. forcing membership
in a branch, actually decides every node at a single condition. -/
theorem decides_all_dense (cc : SquareCCC P) (hd : BranchDecisions T p₀ D)
    (regular : ∀ q ≤ p₀, ∀ x, (∀ r ≤ q, ∃ s ≤ r, D s x) → D q x)
    (p : P) (hp : p ≤ p₀) : ∃ q ≤ p, ∃ B : Branch T, ∀ i, D q (B.node i) := by
  obtain ⟨q,hq,B,hB⟩ := determines_dense cc hd p hp
  refine ⟨q,hq,B,fun i => regular q (hq.trans hp) _ ?_⟩
  intro r hr
  obtain ⟨s,hs,x,hx,he⟩ := hd.dense r (hr.trans (hq.trans hp)) i
  have h := hB s (hs.trans hr) x hx
  rw [he] at h
  exact ⟨s,hs,by rw [h]; exact hx⟩

end Moore.Square
