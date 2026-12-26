import Moore.RowCode

/-!
Recovering the actual labels from a directed family. The only requests
are the names' denotation at each digit and the cofinality requests
below a fixed countable limit. All sets are explicit.
-/
namespace Moore.Iteration
open Moore.Traces Ordinal Cardinal Set Reading Continuum.Value
noncomputable section
variable {P : Type} [Preorder P] {G : Set P}

namespace Label
def digit (t : Table P) (δ : Mu) (n : ℕ) : Set P :=
  {p | ∃ j, (t (δ,n,j)).atCond p}
def high (t : Table P) (δ b : Mu) : Set P :=
  {p | ∃ n j, b ≤ j ∧ (t (δ,n,j)).atCond p}

variable {t : Table P} {δ b : Mu}

theorem digit_dense (h : Ladder t) (l : Order.IsSuccLimit δ.toOrd.val) (n : ℕ)
    (p : P) : ∃ q ≤ p, q ∈ digit t δ n :=
  (some_at ..).mp ((h _ l p).1 n) p le_rfl

theorem high_dense (h : Ladder t) (l : Order.IsSuccLimit δ.toOrd.val) (lt : b < δ)
    (p : P) : ∃ q ≤ p, q ∈ high t δ b := by
  obtain ⟨q,qp,n,m⟩ := (some_at ..).mp ((h _ l p).2.2.2.2 b lt) p le_rfl
  obtain ⟨r,rq,j,z⟩ := (some_at ..).mp m q le_rfl
  exact ⟨r,rq.trans qp,n,j.val,j.property,z⟩

structure Hits (G : Set P) (t : Table P) : Prop where
  total : ∀ δ : Mu, Order.IsSuccLimit δ.toOrd.val → ∀ n, ∃ p ∈ G, p ∈ digit t δ n
  cof : ∀ δ : Mu, Order.IsSuccLimit δ.toOrd.val → ∀ b < δ, ∃ p ∈ G, p ∈ high t δ b

theorem Hits.table (h : Ladder t) (g : DirectedOn (· ≥ ·) G) (hit : Hits G t) :
    ∃ C, GoodLadder C ∧ Log.TableMatches G C (decisions t) := by
  classical
  have tot (δ : Mu) (l : Order.IsSuccLimit δ.toOrd.val) (n : ℕ) :
      ∃ p ∈ G, ∃ j, (t (δ,n,j)).atCond p := hit.total δ l n
  choose p hp f hf using tot
  have exactAt (δ : Mu) (l : Order.IsSuccLimit δ.toOrd.val) (n : ℕ) (j : Mu) :
      f δ l n = j ↔ ∃ q ∈ G, (t (δ,n,j)).atCond q := by
    constructor
    · rintro rfl; exact ⟨_,hp δ l n,hf δ l n⟩
    rintro ⟨q,hq,m⟩
    obtain ⟨z,_,zx,zy⟩ := g _ (hp δ l n) _ hq
    exact (h δ l z).2.1 n _ _ ((t _).down zx (hf δ l n)) ((t _).down zy m)
  have ground (δ : O) (lt : δ < ω₁) (l : Order.IsSuccLimit δ) :
      ∃ u : ℕ → O, (∀ i : Mu, i.toOrd.val = δ → ∀ li : Order.IsSuccLimit i.toOrd.val,
        ∀ n, u n = (f i li n).toOrd.val) := by
    obtain ⟨i,rfl⟩ := muPoint lt
    refine ⟨fun n => (f i l n).toOrd.val,?_⟩
    intro j e
    obtain rfl := ToType.mk.symm.injective (Subtype.ext e)
    exact fun _ _ => rfl

  let C : LadderTable := fun δ =>
    if u : δ < ω₁ ∧ Order.IsSuccLimit δ then (ground δ u.1 u.2).choose else fun _ => 0
  have e (i : Mu) (l : Order.IsSuccLimit i.toOrd.val) (n) :
      C i.toOrd.val n = (f i l n).toOrd.val := by
    have lt := i.toOrd.property.trans_eq (ord_aleph 1)
    simp only [C,lt,l,and_self,↓reduceDIte]
    exact (ground _ lt l).choose_spec i rfl l n
  refine ⟨C,?_,?_⟩
  · intro δ lt l
    obtain ⟨i,rfl⟩ := muPoint lt
    constructor
    · intro m n mn
      obtain ⟨q,_,a,b⟩ := g _ (hp i l m) _ (hp i l n)
      rw [e i l,e i l]
      exact ToType.mk.symm.strictMono ((h i l q).2.2.2.1 m n mn _ _
        ((t _).down a (hf i l m)) ((t _).down b (hf i l n)))
    constructor
    · intro n
      rw [e i l]
      exact ToType.mk.symm.strictMono ((h i l (p i l n)).2.2.1 n _ (hf i l n))
    · intro β low
      obtain ⟨k,rfl⟩ := muPoint (low.trans lt)
      obtain ⟨q,hq,n,j,le,tq⟩ := hit.cof i l k (ToType.mk.symm.lt_iff_lt.mp low)
      refine ⟨n,?_⟩
      rw [e i l,(exactAt i l n j).mpr ⟨q,hq,tq⟩]
      exact ToType.mk.symm.monotone le
  · intro i l n j
    rw [e i l]
    exact (Subtype.val_injective.comp ToType.mk.symm.injective).eq_iff.trans (exactAt i l n j)
end Label
end
end Moore.Iteration
