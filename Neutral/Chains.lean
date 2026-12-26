import Neutral.Shape
/-! End-extension chains and their local tail obligations. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O}

/-- Height-indexed target words and arbitrary increasing row families. Only finitely
many entries per coordinate and uniform cofinality are required. -/
structure Request where
  J : Type
  D : J → LadderTable
  word : O → Word
  slot : O → ℕ → Set J
  more : ∀ η, Monotone (slot η)
  row : ∀ η j (ι : Type) (e : ι → J), (∀ i, e i ∈ slot η j) → Row (D ∘ e) η

namespace Request
variable (R : Request) (a b : O)

def live (Y : Set c.ToType) (n : ℕ) : Set R.J :=
  {i | i ∈ R.slot (otp Y ω₁) n ∧ i ∈ R.slot (otp Y a) n ∧
       i ∈ R.slot (otp Y b) n ∧ i ∈ R.slot (otp Y c) n}

theorem family (Y : Set c.ToType) (n : ℕ) :
    Family (R.D ∘ (Subtype.val : R.live a b Y n → R.J)) a b Y :=
  ⟨R.row _ _ _ _ (fun i => i.property.1), R.row _ _ _ _ (fun i => i.property.2.1),
    R.row _ _ _ _ (fun i => i.property.2.2.1), R.row _ _ _ _ (fun i => i.property.2.2.2)⟩

variable {a b} (K : Cuts a b c)

def test (Y : Set c.ToType) (n : ℕ) (X : Set c.ToType) : Prop :=
  ∀ i ∈ R.live a b Y n, Pass (R.D i) a b K.mu X Y (R.word (otp Y ω₁))

theorem lower {X Y : Set c.ToType} {m n : ℕ} (l : m ≤ n)
    (p : R.test K Y n X) : R.test K Y m X := by
  rintro i ⟨u,v,w,t⟩
  exact p i ⟨R.more _ l u,R.more _ l v,R.more _ l w,R.more _ l t⟩

def Tail (F : I → Set c.ToType) (δ : I) : Prop :=
  ∀ n, ∃ t < δ, ∀ j < δ, t < j → R.test K (F δ) n (F j)
end Request

variable (R : Request) (K : Cuts a b c)

structure Condition (R : Request) (K : Cuts a b c) where
  top : I
  F : I → Set c.ToType
  shape : ∀ i ≤ top, Shape (F i)
  strict : ∀ j ≤ top, ∀ i < j, Ahead a b (F i) (F j)
  cont : ∀ δ ≤ top, Limit δ → ∀ x ∈ F δ, ∃ i < δ, x ∈ F i
  tail : ∀ δ ≤ top, Limit δ → R.Tail K F δ

namespace Condition
variable {R K} (p q : Condition R K)

def extendsAt : Prop := p.top ≤ q.top ∧ ∀ i ≤ p.top, q.F i = p.F i
instance : Preorder (Condition R K) where
  le p q := q.extendsAt p
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans p q r u v := ⟨v.1.trans u.1, fun i h => (u.2 i (h.trans v.1)).trans (v.2 i h)⟩

abbrev last := p.F p.top

theorem sub {i j} (l : i ≤ j) (u : j ≤ p.top) : p.F i ⊆ p.F j := by
  obtain rfl|g := eq_or_lt_of_le l
  · exact Subset.refl _
  · exact (p.strict j u i g).sub

theorem keep (l : q ≤ p) : p.last ⊆ q.last := by
  have h := q.sub l.1 le_rfl
  rwa [l.2 _ le_rfl] at h

theorem merge {F : I → Set c.ToType} {δ : I}
    (h : δ ≤ p.top) (e : ∀ i ≤ δ, F i = p.F i) (l : Limit δ) :
    (∀ x ∈ F δ, ∃ i < δ, x ∈ F i) ∧ R.Tail K F δ := by
  constructor
  · intro x hx
    rw [e _ le_rfl] at hx
    obtain ⟨i,hi,t⟩ := p.cont δ h l x hx
    exact ⟨i,hi,by rwa [e _ hi.le]⟩
  · intro n
    obtain ⟨i,b,t⟩ := p.tail δ h l n
    refine ⟨i,b,fun j u v => ?_⟩
    rw [e _ le_rfl,e _ u.le]
    exact t j u v

theorem append {Z : Set c.ToType} (s : Z.Countable) :
    ∃ q ≤ p, p.top < q.top ∧ ∀ i ≤ q.top, p.top < i → Z ⊆ q.F i := by
  let : NoMaxOrder I := ⟨fun i => ⟨_,ListStep.Tower.next_high i⟩⟩
  obtain ⟨Y,y,z,g⟩ := extend_shape K (p.shape _ le_rfl) s
  let F : I → Set c.ToType := fun i => if i ≤ p.top then p.F i else Y
  have old (i) (h : i ≤ p.top) : F i = p.F i := ite_eq_left_iff.mpr fun n => (n h).elim
  have fresh (i) (h : p.top < i) : F i = Y := ite_eq_right h.not_ge
  have lim (δ) (h : δ ≤ Order.succ p.top) (l : Limit δ) : δ ≤ p.top := by
    by_contra! m
    obtain ⟨i,v,w⟩ := l.2 _ m
    exact (Order.succ_le_of_lt v).not_gt (w.trans_le h)
  have step (i j) (g : i < j) (h : j ≤ Order.succ p.top) : i ≤ p.top :=
    Order.lt_succ_iff.mp (g.trans_le h)
  refine ⟨⟨Order.succ p.top,F,?_,?_,?_,?_⟩,⟨(Order.lt_succ _).le,old⟩,Order.lt_succ _,
    fun i _ h => (fresh i h).symm ▸ z⟩
  · intro i _
    rcases le_or_gt i p.top with h|h
    · rw [old i h]; exact p.shape i h
    · rw [fresh i h]; exact y
  · intro j hj i hi
    have t := step i j hi hj
    rw [old _ t]
    rcases le_or_gt j p.top with h|h
    · rw [old j h]; exact p.strict j h i hi
    · rw [fresh j h]; exact g.shrink (p.sub t le_rfl)
  · intro δ h l
    have t := lim _ h l
    exact (p.merge t (fun i u => old i (u.trans t)) l).1
  · intro δ h l
    have t := lim _ h l
    exact (p.merge t (fun i u => old i (u.trans t)) l).2

theorem inhabited (R : Request) (K : Cuts a b c) : Nonempty (Condition R K) := by
  obtain ⟨X,s,_⟩ := thicken K.mu.le countable_empty
  obtain ⟨i,_,min⟩ := wellFounded_lt.has_min (univ : Set I) ⟨Syntax.firstLimit,mem_univ _⟩
  have bad (j : I) (h : j ≤ i) (k : I) (l : k < j) : False := min k (mem_univ _) (l.trans_le h)
  have no (j : I) (h : j ≤ i) (l : Limit j) : False :=
    l.1.elim fun k t => bad j h k t
  exact ⟨i,fun _ => X,fun _ _ => s,fun _ h _ l => (bad _ h _ l).elim,
    fun _ h l => (no _ h l).elim,fun _ h l => (no _ h l).elim⟩

theorem join {G : Set (Condition R K)} (d : DirectedOn (· ≥ ·) G) :
    ∃ F : I → Set c.ToType, ∀ p ∈ G, ∀ i ≤ p.top, F i = p.F i := by
  have each (i : I) : ∃ x, ∀ p ∈ G, i ≤ p.top → x = p.F i := by
    by_cases h : ∃ p ∈ G, i ≤ p.top
    · obtain ⟨p,hp,u⟩ := h
      refine ⟨p.F i,fun q hq v => ?_⟩
      obtain ⟨r,_,a,b⟩ := d p hp q hq
      exact (a.2 i u).symm.trans (b.2 i v)
    · exact ⟨∅,fun p m l => (h ⟨p,m,l⟩).elim⟩
  choose F e using each
  exact ⟨F,fun p m i l => e i p m l⟩
end Condition
end
end Neutral.Compact
