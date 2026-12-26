import Moore.IterationContinuum
import Moore.Quotient

/-!
A world is a set of raw ground conditions. The order of block labels is
fixed, while availability and ladder comparisons are names. Even singletons
are worlds, so constructing the order needs no generic filter.
-/
namespace Moore.Iteration
open Moore.Traces Set
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]

structure Skeleton (A : Type u) (L : Type v) (B : Type z)
    [PartialOrder B] [OrderTop B] extends Frame A where
  shape : O → Set A → Prop
  value : O → Option L → B
  blank : ∀ k, value k none = ⊤

structure Signals (A : Type u) (L : Type v) where
  named : L → Prop
  test : L → Set A → Set A → Plan A L → Prop
  accepts : Option L → Plan A L → Prop
  nil : ∀ p, accepts none p

namespace Skeleton
variable (S : Skeleton A L B) (D : O → Signals A L)

def le (j : O) (p q : Plan A L) : Prop :=
  S.nodes q.gens j ⊆ S.nodes p.gens j ∧ Enlarges (p.data j) (q.data j) ∧
  S.value j (p.data j).block ≤ S.value j (q.data j).block

def before (k : O) (p q : Plan A L) : Prop := ∀ j < k, S.le j p q

theorem refl (k : O) (p : Plan A L) : S.before k p p :=
  fun _ _ => ⟨Subset.rfl,en_self _,le_rfl⟩

theorem trans {k : O} {p q r : Plan A L} (h : S.before k p q) (f : S.before k q r) :
    S.before k p r :=
  fun j hj => ⟨(f j hj).1.trans (h j hj).1,
    ⟨(f j hj).2.1.1.trans (h j hj).2.1.1,(f j hj).2.1.2.trans (h j hj).2.1.2⟩,
    (h j hj).2.2.trans (f j hj).2.2⟩

def Sat (k : O) (w : Set (Plan A L)) (q : Plan A L) : Prop :=
  ∃ p ∈ w, S.before k p q

def Positive (k : O) (w : Set (Plan A L)) (a : Plan A L → Prop) : Prop :=
  ∃ q, S.Sat k w q ∧ a q

def language : Language A L (Set (Plan A L)) B where
  toFrame := S.toFrame
  shape := S.shape
  admits := S.Sat
  named k := (D k).named
  read k w l y x := S.Positive k w ((D k).test l y x)
  allowed k w d := (d = none ∨ w = ∅) ∨ S.Positive k w ((D k).accepts d)
  block k _ := S.value k
  blankOk _ _ := Or.inl (Or.inl rfl)
  blankTop k _ := S.blank k

theorem sat_self (k : O) (p : Plan A L) : S.Sat k {p} p :=
  ⟨p,mem_singleton _,S.refl k p⟩

theorem step (k : O) (p q : Plan A L) :
    Step (S.language D) k p q ↔ S.le k p q :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2 _ (S.sat_self k p)⟩,fun h => ⟨h.1,h.2.1,fun _ _ => h.2.2⟩⟩

theorem through (i : O) (p q : Plan A L) :
    Through (S.language D) i p q ↔ S.before (Order.succ i) p q := by
  simp only [Through,before,S.step,Order.lt_succ_iff]

theorem persistent : Persistent (S.language D) := by
  rintro k p q steps w ⟨r,hr,rp⟩
  exact ⟨r,hr,S.trans rp (fun j h => (S.step D j p q).mp (steps j h))⟩

theorem live (α : O) : Nonvacuous (S.language D) α :=
  fun _ _ p _ => ⟨{p},S.sat_self _ _⟩

theorem force {k : O} {p : Plan A L} {a : Plan A L → Prop} :
    (∀ w, S.Sat k w p → S.Positive k w a) ↔ ∃ q, S.before k p q ∧ a q := by
  constructor
  · intro h
    obtain ⟨q,⟨r,hr,le⟩,hq⟩ := h _ (S.sat_self k p)
    obtain rfl := mem_singleton_iff.mp hr
    exact ⟨q,le,hq⟩
  · rintro ⟨q,le,hq⟩ w ⟨r,hr,rp⟩
    exact ⟨q,⟨r,hr,S.trans rp le⟩,hq⟩

variable {i : O} {G : Set (Plan A L)}

structure Directed (i : O) (G : Set (Plan A L)) : Prop where
  nonempty : G.Nonempty
  good : ∀ p ∈ G, Good (S.language D) i p
  link : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, S.before (Order.succ i) r p ∧ S.before (Order.succ i) r q

theorem Directed.member (h : S.Directed D i G) {p} (hp : p ∈ G) :
    Member (S.language D) i G p := ⟨h.good _ hp,p,hp,S.refl _ _⟩

theorem Directed.finite (h : S.Directed D i G) {I : Type*} {s : Set I} (hs : s.Finite)
    (P : I → Set (Plan A L) → Prop)
    (each : ∀ t ∈ s, ∃ p ∈ G, ∀ w, S.Sat (Order.succ i) w p → P t w) :
    ∃ p ∈ G, ∀ w, S.Sat (Order.succ i) w p → ∀ t ∈ s, P t w := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := h.nonempty
    exact ⟨p,hp,by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨p,hp,all⟩ := ih (fun t ht => each t (mem_insert_of_mem _ ht))
    obtain ⟨q,hq,one⟩ := each _ (mem_insert _ _)
    obtain ⟨r,hr,rp,rq⟩ := h.link p hp q hq
    refine ⟨r,hr,?_⟩
    rintro w ⟨u,hu,ur⟩ t (rfl|ht)
    · exact one w ⟨u,hu,S.trans ur rq⟩
    · exact all w ⟨u,hu,S.trans ur rp⟩ _ ht

theorem decide {k : O} {a : Plan A L → Prop} (h : S.Positive k G a) :
    ∃ p ∈ G, ∀ w, S.Sat k w p → S.Positive k w a := by
  obtain ⟨q,⟨p,hp,pq⟩,ok⟩ := h
  exact ⟨p,hp,S.force.mpr ⟨q,pq,ok⟩⟩

theorem filter (h : S.Directed D i G) : PrefixFilter (S.language D) i G := by
  obtain ⟨p,hp⟩ := h.nonempty
  let k := Order.succ i
  let F := S.language D
  refine ⟨⟨p,h.member S D hp⟩,?_,?_,?_⟩
  · rintro x y ⟨_,a,ha,ax⟩ ⟨_,b,hb,by'⟩
    obtain ⟨r,hr,u,v⟩ := h.link a ha b hb
    exact ⟨r,h.member S D hr,(S.through D _ _ _).mpr (S.trans u ax),
      (S.through D _ _ _).mpr (S.trans v by')⟩
  · intro s hs checked
    have block : ∃ q ∈ G, ∀ w, S.Sat k w q → F.allowed k w s.entry.block := by
      rcases checked.1 with (eq|e)|m
      · exact ⟨p,hp,fun _ _ => Or.inl (Or.inl eq)⟩
      · exact (h.nonempty.ne_empty e).elim
      obtain ⟨q,hq,f⟩ := S.decide m
      exact ⟨q,hq,fun w hw => Or.inr (f w hw)⟩
    let need (t : Set A × O × L) (x : Set A) (w : Set (Plan A L)) :=
      F.Below k x t.1 → t.2.1 < F.height x → F.read k w t.2.2 t.1 x
    have each (t : Set A × O × L) (ht : t ∈ s.entry.tests) (x : Set A)
        (hx : x ∈ s.nodes) : ∃ q ∈ G, ∀ w, S.Sat k w q → need t x w := by
      by_cases hxy : F.Below k x t.1 ∧ t.2.1 < F.height x
      · have pass : F.read k G t.2.2 t.1 x :=
          checked.2.passes (mem_image_of_mem _ ht) hx hxy.1 hxy.2
        obtain ⟨q,hq,f⟩ := S.decide pass
        exact ⟨q,hq,fun w hw _ _ => f w hw⟩
      · exact ⟨p,hp,fun _ _ a b => (hxy ⟨a,b⟩).elim⟩
    obtain ⟨q,hq,full⟩ := h.finite S D s.entry.finiteTests
      (fun t w => ∀ x ∈ s.nodes, need t x w)
      (fun t ht => h.finite S D hs.finite (need t) (each t ht))
    obtain ⟨b,hb,allowed⟩ := block
    obtain ⟨r,hr,rq,rb⟩ := h.link q hq b hb
    refine ⟨r,h.member S D hr,?_⟩
    rintro w ⟨u,hu,ur⟩
    refine ⟨allowed w ⟨u,hu,S.trans ur rb⟩,checked.2.chain,s.entry.finiteDec,
      s.entry.finiteTests.image _,checked.2.anchored,checked.2.decor,?_,?_⟩
    · rintro _ _ _ ⟨t,ht,eq⟩
      cases eq
      exact checked.2.tested (mem_image_of_mem _ ht)
    · rintro _ _ _ ⟨t,ht,eq⟩ x hx l m
      cases eq
      exact full w ⟨u,hu,S.trans ur rq⟩ t ht x hx l m
  · intro _ _ move
    exact ⟨p,h.member S D hp,fun _ _ => move⟩

end Skeleton
end
end Moore.Iteration
