import Neutral.Compress
/-! The data read from a generic condition omit cofinality premises
on the cuts. Those premises may fail in the extension. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

structure Shard (R : Request) (a b : O) {c : O} (hc : ω₁ < c) where
  top : I
  F : I → Set c.ToType
  shape : ∀ i ≤ top, Shape (F i)
  strict : ∀ j ≤ top, ∀ i < j, Ahead a b (F i) (F j)
  cont : ∀ δ ≤ top, Limit δ → ∀ x ∈ F δ, ∃ i < δ, x ∈ F i
  tail : ∀ δ ≤ top, Limit δ → ∀ n, ∃ t < δ, ∀ j < δ, t < j →
    ∀ i ∈ R.live a b (F δ) n, Pass (R.D i) a b hc (F j) (F δ) (R.word (otp (F δ) ω₁))

namespace Shard
variable {hc : ω₁ < c} {K : Cuts a b c}

instance : Preorder (Shard R a b hc) where
  le p q := q.top ≤ p.top ∧ ∀ i ≤ q.top, p.F i = q.F i
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ u v := ⟨v.1.trans u.1,fun i h => (u.2 i (h.trans v.1)).trans (v.2 i h)⟩

def extract (p : Condition R K) : Shard R a b K.mu :=
  ⟨p.top,p.F,p.shape,p.strict,p.cont,p.tail⟩

theorem mono : Monotone (extract (R := R) (K := K)) :=
  fun _ _ h => ⟨h.1,h.2⟩

theorem hit (x : c.ToType) (p : Condition R K) :
    ∃ q ≤ p, x ∈ (extract q).F (extract q).top := by
  obtain ⟨q,l,m,h⟩ := p.append (countable_singleton x)
  exact ⟨q,l,h _ le_rfl m (mem_singleton _)⟩

structure Generic (G : Set (Shard R a b hc)) : Prop where
  dir : DirectedOn (· ≥ ·) G
  full : ∀ x, ∃ p ∈ G, x ∈ p.F p.top

theorem join {G : Set (Shard R a b hc)} (d : DirectedOn (· ≥ ·) G) :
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

variable {G : Set (Shard R a b hc)}

theorem Generic.high (g : Generic G) (i : I) : ∃ p ∈ G, i ≤ p.top := by
  obtain ⟨F,e⟩ := join g.dir
  by_contra! h
  have u : (⋃ j ∈ Iio i, {x | x ∈ F j ∧ ∃ p ∈ G, p.top = j}).Countable := by
    apply (Branches.initial_countable i).biUnion
    intro j _
    by_cases a : ∃ p ∈ G, p.top = j
    · obtain ⟨p,m,rfl⟩ := a
      rw [e p m _ le_rfl]
      exact (p.shape _ le_rfl).small.mono fun _ z => z.1
    exact countable_empty.mono fun _ z => (a z.2).elim
  have v : (Set.univ : Set I).Countable := (u.preimage (up_mono hc.le).injective).mono (by
    intro j _
    obtain ⟨p,m,l⟩ := g.full (up hc.le j)
    exact mem_iUnion₂.mpr ⟨p.top,h p m,by rwa [e p m _ le_rfl],p,m,rfl⟩)
  have := Branches.level_uncountable
  exact not_countable_univ (α := I) v

end Shard
end
end Neutral.Compact
