import Moore.HullPlacement

/-!
# Construction of ground hulls and the richness criterion

The combinatorial closure rules are uniform in the seed parameters.
The hypothesis on the successor step is separate and only applies
to hulls closed under a further fixed list of operations.
-/

namespace Moore.Iteration.Skolem

open Moore.Traces Set Cardinal Tag
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B}
  {G : Geometry F} {C : AntichainChoice U} {S : Set (Tag A L U)}

namespace Standard
variable (h : Standard G C S)
include h

theorem internal {α : O} {p : Plan A L} (hp : Good F α p) (mp : plan p ∈ S) :
    InternalPlan F (objects S) p := by
  have all : parts F p ⊆ objects S := by
    intro a ha
    apply h.closed [plan p] (by simp [mp])
    change raw a ∈ (unpacked F p).val
    rw [unpacked,dite_eq_left (show ∃ β, Good F β p from ⟨α,hp⟩)]
    exact ⟨a,ha,rfl⟩
  constructor
  · intro g hg
    exact ⟨(hp.gen _ hg).1,all (Or.inl (Or.inl (Or.inl ⟨g,hg,rfl⟩))),
      all (Or.inl (Or.inl (Or.inr ⟨g,hg,rfl⟩)))⟩
  · intro k hk
    obtain ⟨s,hs,off⟩ := hp.data
    obtain ⟨i,rfl⟩ := (hs k (by_contra fun no => hk (off _ no))).2
    exact ⟨i,all (Or.inl (Or.inr ⟨i,hk,rfl⟩)),rfl⟩
  · intro k x a ha
    have ne : p.data k ≠ blank := by
      intro e
      rw [e] at ha
      exact ha
    exact ⟨all (Or.inr (mem_iUnion₂.mpr ⟨k,ne,(x,a),ha,rfl⟩)),(hp.typed k).1 x a ha⟩

theorem bare_mem (e : Finset (Gen A)) (he : F.Internal (objects S) e) :
    plan (bare e) ∈ S := by
  induction e using Finset.induction_on with
  | empty => exact h.closed [] (by simp) (by simp [rules])
  | @insert g e _ ih =>
    obtain ⟨cnt,mx,mk⟩ := he g (Finset.mem_insert_self g e)
    have mg : gen g ∈ S :=
      h.closed [node ⟨g.body,cnt⟩,level g.top]
        (by simp [h.knows_node cnt mx,h.knows_level mk]) rfl
    have me := ih (fun x hx => he x (Finset.mem_insert_of_mem hx))
    exact h.closed [gen g,plan (bare e)] (by simp [mg,me]) rfl

def elementary : Elementary F (objects S) U where
  knows p := plan p ∈ S
  knowsU t := factor t ∈ S
  knowsD D := dense D ∈ S
  model := h.model
  unpack := fun _ _ hp mp => h.internal hp mp
  pack := h.bare_mem
  project := by
    intro α β e D ma mb me md
    exact h.closed [level α,level β,plan e,dense D]
      (by simp [h.knows_level ma,h.knows_level mb,me,md]) rfl
  reflect := by
    intro α β e D p t ma mb me md mp mt yes
    have ok := h.closed [level α,level β,plan e,dense D,plan p,factor t]
      (by simp [h.knows_level ma,h.knows_level mb,me,md,mp,mt])
    exact witness (φ := fun _ : Unit => Witness F α β e D p t) (tag := plan) ok (j := ()) yes

theorem zero_closed : ClosedAtZero F h.elementary C := by
  intro D md t cnt u hu
  have md' : dense D ∈ S := md
  apply h.closed [dense D] (by simp [md'])
  change factor u ∈ (zeroChoices C D).val
  unfold zeroChoices
  dsimp only
  rw [dite_eq_left cnt]
  exact ⟨u,hu,rfl⟩

theorem iterate (hF : Persistent F) (cc : Continuum.CCC U) (α : O)
    (ma : F.obj α ∈ objects S)
    (step : ∀ i < α, F.obj i ∈ objects S →
      Master F h.elementary i → Master F h.elementary (Order.succ i)) :
    Master F h.elementary α :=
  iterate_master F hF h.elementary C h.zero_closed cc h.zero
    (fun _ _ => h.succ) (fun _ _ => h.pred) step α le_rfl ma

end Standard

variable {J X : Type*} [Countable J] {α : O}

/-- Additional rules attached to a specified countable list of queries.
These choose witnesses for arbitrary plan/product-entry pairs, without
any density hypothesis. -/
def queries (φ : J → Plan A L → U → X → Prop) (tag : X → Tag A L U) :
    Rule (Tag A L U)
  | [plan p,factor t] => witnesses (fun j => φ j p t) tag
  | _ => ⟨∅,countable_empty⟩

structure Ready (G : Geometry F) (C : AntichainChoice U) (extra : Rule (Tag A L U))
    (α : O) (p : Plan A L) (s : Set (Tag A L U)) (φ : J → Plan A L → U → X → Prop)
    (tag : X → Tag A L U) (S : Set (Tag A L U)) : Prop where
  std : Standard G C S
  auxiliary : Closed extra S
  stage : F.obj α ∈ objects S
  known : plan p ∈ S
  params : s ⊆ S
  families : ∀ j, dense (fun r t => ∃ x, φ j r t x) ∈ S
  reflect : ∀ j r t, plan r ∈ S → factor t ∈ S → (∃ x, φ j r t x) →
    ∃ x, tag x ∈ S ∧ φ j r t x

theorem prepare (G : Geometry F) (C : AntichainChoice U) (extra : Rule (Tag A L U))
    (α : O) (p : Plan A L) (s : Set (Tag A L U)) (hs : s.Countable)
    (φ : J → Plan A L → U → X → Prop) (tag : X → Tag A L U) :
    ∃ S, Ready G C extra α p s φ tag S := by
  let d := fun j => dense (fun r t => ∃ x, φ j r t x)
  let params := insert (raw (F.obj α)) (insert (plan p) (s ∪ range d))
  have small : params.Countable := ((hs.union (countable_range _)).insert _).insert _
  let all := together (rules G C) (together extra (queries φ tag))
  let S := hull all params
  have le : params ⊆ S := contains all params
  obtain ⟨main,aux⟩ := closed_union.mp (closed_hull all params)
  obtain ⟨more,reflect⟩ := closed_union.mp aux
  refine ⟨S,⟨countable all small,main⟩,more,le (Or.inl rfl),le (Or.inr (Or.inl rfl)),
    fun _ hx => le (Or.inr (Or.inr (Or.inl hx))),
    fun j => le (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩))),?_⟩
  intro j r t mr mt yes
  have ok := reflect [plan r,factor t] (by simp; exact ⟨mr,mt⟩)
  exact witness (φ := fun j => φ j r t) (tag := tag) ok yes

/-- The outstanding transfer at successors. The extra rule can include
the Skolem functions of the ambient forcing structure. It is fixed
independently of all requested parameters and decision predicates. -/
def Successors (G : Geometry F) (C : AntichainChoice U) (extra : Rule (Tag A L U)) (α : O) :
    Prop :=
  ∀ S, ∀ h : Standard G C S, Closed extra S → F.obj α ∈ objects S →
    ∀ i < α, F.obj i ∈ objects S →
      Master F h.elementary i → Master F h.elementary (Order.succ i)

variable {extra : Rule (Tag A L U)}

theorem rich {D : AntichainChoice Unit} {more : Rule (Tag A L Unit)}
    (steps : Successors G D more α) : Rich F α := by
  intro p _ s hs J cnt φ
  let params : Set (Tag A L Unit) := insert (factor ()) (raw '' s)
  obtain ⟨S,H⟩ := prepare G D more α p params ((hs.image _).insert _)
    (fun j r _ b => φ j r b) (raw ∘ F.obj)
  have unit : factor () ∈ S := H.params (Or.inl rfl)
  have m : ModelAt F α (objects S) H.std.elementary :=
    ⟨H.std.small,fun _ _ => H.std.shape,H.std.zero,H.stage,fun _ _ => H.std.succ,
      fun _ _ => H.std.pred,unit,steps S H.std H.auxiliary H.stage⟩
  exact ⟨objects S,H.std.elementary,m,H.known,fun a ha => H.params (Or.inr ⟨a,ha,rfl⟩),
    H.families,fun j r mr => H.reflect j r () mr unit⟩

/-- One master condition gives a countable bound on all possible
decisions about a maximal antichain in the future poset. The known
decision family and reflection premises of `preserves_ccc` are obtained
from the same hull construction as for the ground cardinal argument. -/
theorem antichain_bound (hF : Persistent F) (cc : Continuum.CCC U)
    (steps : Successors G C extra α) (T : AntichainName F α U) {p : Plan A L}
    (hp : Good F α p) :
    ∃ q, Good F α q ∧ Through F α q p ∧
      {x | ∃ u, Good F α u ∧ Through F α u q ∧ T.decides u x}.Countable := by
  obtain ⟨S,H⟩ := prepare G C extra α p ∅ countable_empty
    (fun (_ : Unit) r t x => T.decides r x ∧ t ≤ x) factor
  have master := H.std.iterate hF cc α H.stage (steps S H.std H.auxiliary H.stage)
  obtain ⟨q,hq,le,mq,_⟩ := add_master F hF H.std.model H.std.small (fun _ _ => H.std.shape)
    hp (H.std.internal hp H.known)
  have count : {t | H.std.elementary.knowsU t}.Countable :=
    H.std.count.preimage (f := factor) (by intro x y e; exact Tag.factor.inj e)
  exact ⟨q,hq,le,preserves_ccc F H.std.elementary master count T
    (H.families ()) (H.reflect ()) mq⟩

end
end Moore.Iteration.Skolem

