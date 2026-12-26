import Neutral.Glue
/-! A fixed choice of dense extension for each finite guard. Projections
closed under its last-node operation supply the unbounded family. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set Moore.Iteration.Skolem
open scoped Classical
noncomputable section
variable {a b c : O} {K : Cuts a b c} {R : Request}

def dense (E : Set (Condition R K)) := ∀ p, ∃ q ≤ p, q ∈ E

structure Reply (p : Condition R K) (E : Set (Condition R K)) (x : c.ToType)
    (g : Finset c.ToType) where
  q : Condition R K
  hit : dense E → q ∈ E
  extendsP : q ≤ p
  bigger : p.top < q.top
  added : ∀ i ≤ q.top, p.top < i → insert x (g : Set c.ToType) ⊆ q.F i

def respond (p : Condition R K) (E : Set (Condition R K)) (x : c.ToType)
    (g : Finset c.ToType) : Reply p E x g := Classical.choice (by
  obtain ⟨r,rp,b,j⟩ := p.append (g.finite_toSet.countable.insert x)
  have w : ∃ q ≤ r, dense E → q ∈ E := by
    by_cases h : dense E
    · obtain ⟨q,u,v⟩ := h r
      exact ⟨q,u,fun _ => v⟩
    · exact ⟨r,le_rfl,fun m => (h m).elim⟩
  obtain ⟨q,qr,l⟩ := w
  refine ⟨q,l,qr.trans rp,b.trans_le qr.1,?_⟩
  intro i hi m
  by_cases u : i ≤ r.top
  · rw [qr.2 _ u]
    exact j i u m
  · exact (j _ le_rfl b).trans (by rw [← qr.2 _ le_rfl]; exact q.sub (le_of_not_ge u) hi))

def predecessors (K : Cuts a b c) (x : c.ToType) : Set c.ToType :=
  if h : x.toOrd.val < ω₁ then
    up K.mu.le '' Iio (ToType.mk ⟨_,h⟩ : I)
  else ∅

theorem pred_count (x : c.ToType) : (predecessors K x).Countable := by
  unfold predecessors
  split
  · exact (Branches.initial_countable _).image _
  · exact countable_empty

theorem pred_down {X : Set c.ToType} (s : X.Countable)
    (d : ∀ x ∈ X, predecessors K x ⊆ X) : InitialMu X := by
  refine initial_of_down K.mu.le s ?_
  intro i j hi l
  apply d _ hi
  have u := (up_val K.mu.le i).trans_lt i.toOrd.property
  rw [predecessors,dite_eq_left u]
  have e : (ToType.mk ⟨_,u⟩ : I) = i := ToType.mk.symm.injective
    (Subtype.ext (by simp [ToType.toOrd,up]))
  rw [e]
  exact ⟨j,l,rfl⟩

namespace Reply
variable (p : Condition R K) (E : Set (Condition R K)) (x : c.ToType)

def pool : Set (Set c.ToType) :=
  {X | InitialMu X ∧ ∀ g : Finset c.ToType, ↑g ⊆ X → (respond p E x g).q.last ⊆ X}

def close (l : List c.ToType) : Outputs c.ToType :=
  ⟨(respond p E x l.toFinset).q.last ∪ ⋃ i ∈ l, predecessors K i,
    ((respond p E x l.toFinset).q.shape _ le_rfl).small.union
      (l.finite_toSet.countable.biUnion fun _ _ => pred_count _)⟩

theorem unbounded : Unbounded (pool p E x) := by
  intro S s
  let X := hull (close p E x) S
  have sm : X.Countable := countable _ s
  have cl : Closed (close p E x) X := closed_hull _ _
  refine ⟨X,⟨pred_down (K := K) sm ?_,?_⟩,sm,contains _ _⟩
  · intro i m y l
    exact cl [i] (by simpa using m) (.inr (mem_iUnion₂.mpr ⟨i,by simp,l⟩))
  · intro g l y h
    apply cl g.toList (fun _ m => l (Finset.mem_toList.mp m))
    exact .inl (by rwa [Finset.toList_toFinset])

theorem serve :
    ∃ f : Finset c.ToType → Set c.ToType, (∀ t, (f t).Countable) ∧
      ∀ Y, InitialMu Y → FClosed f Y → ∀ n, ∃ g : Finset c.ToType, ↑g ⊆ Y ∧
        let q := (respond p E x g).q
        ∀ i ≤ q.top, p.top < i → R.test K Y n (q.F i) := by
  obtain ⟨F,f,s,w⟩ := oscillation K (unbounded p E x) (fun _ h => h.1)
  refine ⟨f,s,fun Y y cl n => ?_⟩
  by_cases h : (R.live a b Y n).Nonempty
  · have : Nonempty (R.live a b Y n) := h.to_subtype
    let B := R.family a b Y n
    obtain ⟨t,_,sub,u⟩ := w Y y cl _ _ B (R.word (otp Y ω₁))
    obtain ⟨G,fin,inside,res⟩ := B.guards K.mu (fun i => (u i).1)
    let g := fin.toFinset
    have eq : (g : Set c.ToType) = G := fin.coe_toFinset
    have small : (g : Set c.ToType) ⊆ F.pick t := eq.symm ▸ inside
    refine ⟨g,small.trans sub,?_⟩
    let r := respond p E x g
    intro _ i hi l j hj
    have X : r.q.F i ⊆ F.pick t :=
      (r.q.sub hi le_rfl).trans ((F.mem t).2 g small)
    have ins : G ⊆ r.q.F i := by
      rw [← eq]
      exact (subset_insert x _).trans (r.added i hi l)
    exact (res _ (r.q.shape i hi).initial ins X ⟨j,hj⟩ _).mpr (u ⟨j,hj⟩).2
  · exact ⟨∅,by simp,fun _ _ _ j hj => (h ⟨j,hj⟩).elim⟩
end Reply
end
end Neutral.Compact
