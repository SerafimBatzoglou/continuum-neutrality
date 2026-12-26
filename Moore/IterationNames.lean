import Moore.IterationSize

/-!
# Boolean names for the trace iteration

Each Boolean value has a small positive antichain. Counting bounded
subsets of the small presentation gives the bound on names. We construct
a complete projection to each prefix and prove that names for small
subsets are read entirely through a single projection.
-/

namespace Moore.Iteration
open Moore.Traces Set Cardinal
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ τ : Cardinal.{0}} {α β : O}

variable {P I : Type} [Preorder P] {κ : Cardinal.{0}}

/-- The positive part of a nice name for one bit. -/
def readSet (s : Set P) : Value P := Value.close fun p => ∃ q ∈ s, p ≤ q

theorem positive (x : Value P) :
    ∃ s : Set P, s.Pairwise Continuum.Incompatible ∧ readSet s = x := by
  obtain ⟨s,sub,anti,max⟩ := Continuum.antichain {p | x.atCond p}
  refine ⟨s,anti,Value.ext fun p => ?_⟩
  constructor
  · intro h
    apply x.regular
    intro q hq
    obtain ⟨r,hr,t,ht,hrt⟩ := h q hq
    exact ⟨r,hr,x.down hrt (sub ht)⟩
  · intro h q hq
    obtain ⟨t,ht,r,hr,hrt⟩ := max q (x.down hq h)
    exact ⟨r,hr,t,ht,hrt⟩

theorem antichain_small (cc : Continuum.ChainCondition κ P)
    {s : Set P} (h : s.Pairwise Continuum.Incompatible) : #s < κ := by
  by_contra! big
  obtain ⟨i,j,ne,c⟩ := cc.many (fun x : s => x.val) big
  exact h i.property j.property (fun e => ne (Subtype.ext e)) c

omit [Preorder P] in
/-- All positive antichains, even at a regular limit θ, fit in a
single alphabet of size τ. -/
theorem bounded_sets (inf : ℵ₀ ≤ τ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (size : #P ≤ τ) : #{s : Set P // #s < θ} ≤ τ := by
  let X (i : Index θ) := {s : Set P // #s ≤ i.toOrd.val.card}
  have small (i : Index θ) : #(X i) ≤ τ :=
    (mk_bounded_set_le _ _).trans ((power_le_power_right (max_le size inf)).trans
      (pow _ (lt_ord.mp i.toOrd.property)))
  let idx (s : {s : Set P // #s < θ}) : Index θ :=
    Ordinal.ToType.mk ⟨(#s.val).ord,ord_lt_ord.mpr s.property⟩
  let enc (s : {s : Set P // #s < θ}) : Σ i, X i :=
    ⟨idx s,s.val,by simp [idx,Ordinal.ToType.toOrd]⟩
  have inj : Function.Injective enc := by
    intro s t e
    exact Subtype.ext (congrArg (fun a : Σ i, X i => a.2.val) e)
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => τ) small).trans
  rw [sum_const,lift_id,lift_id,mk_ord_toType]
  exact (mul_le_mul' le le_rfl).trans_eq (mul_eq_self inf)

theorem names_bound (inf : ℵ₀ ≤ τ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (size : #P ≤ τ)
    (cc : Continuum.ChainCondition θ P) (hi : #I < θ) : #(I → Value P) ≤ τ := by
  let C := {s : Set P // #s < θ}
  have surj : Function.Surjective (fun e : C => readSet e.val) := by
    intro x
    obtain ⟨s,hs,eq⟩ := positive x
    exact ⟨⟨s,antichain_small cc hs⟩,eq⟩
  have v := (mk_le_of_surjective surj).trans (bounded_sets inf le pow size)
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right v).trans (pow _ hi)

variable {F : Language A L W B} {R : Presentation F α} {S : Presentation F β}

structure Restriction (R : Presentation F α) (S : Presentation F β) where
  map : Continuum.Projection (Cond F R) (Cond F S)
  down : ∀ p, Through F β (map.proj p).plan p.plan
  up : ∀ p, Through F β p.plan (map.proj p).plan

theorem restriction (R : Presentation F α) (S : Presentation F β)
    (hb : β ≤ α) : Nonempty (Restriction R S) := by
  have ex (p : Cond F R) :
      ∃ q : Cond F S, Through F β q.plan p.plan ∧ Through F β p.plan q.plan := by
    obtain ⟨r,hr,hrp,hpr⟩ := restrict F R.persistent hb p.good
    obtain ⟨q,rfl⟩ := S.cover hr
    exact ⟨q,hrp,hpr⟩
  choose m down up using ex
  refine ⟨⟨⟨m,?_,?_⟩,down,up⟩⟩
  · intro p q hpq
    exact through_trans F R.persistent (down p)
      (through_trans F R.persistent (through_shrink F hb hpq) (up q))
  · intro p s hs
    have hsp := through_trans F R.persistent (show Through F β s.plan (m p).plan from hs) (down p)
    obtain ⟨r,hr,hrp,hrs⟩ := reduction F R.persistent hb p.good s.good hsp
    obtain ⟨u,rfl⟩ := R.cover hr
    exact ⟨u,hrp,through_trans F R.persistent (down u) hrs⟩


theorem Restriction.read (π : Restriction R S)
    (s : Set (Cond F R)) (hs : ∀ x ∈ s, Good F β x.plan) (p : Cond F R) :
    (readSet s).atCond p ↔ (readSet (π.map.proj '' s)).atCond (π.map.proj p) := by
  constructor
  · intro h t ht
    obtain ⟨q,hq,qt⟩ := π.map.lift p t ht
    obtain ⟨r,hr,x,hx,rx⟩ := h q hq
    exact ⟨π.map.proj r,(π.map.mono hr).trans qt,_,mem_image_of_mem _ hx,π.map.mono rx⟩
  · intro h q hq
    obtain ⟨u,hu,_,⟨x,hx,rfl⟩,ux⟩ := h _ (π.map.mono hq)
    obtain ⟨r,hr,ru⟩ := π.map.lift q u hu
    have le : Through F β (π.map.proj r).plan (π.map.proj x).plan := ru.trans ux
    exact ⟨r,hr,x,hx,through_prefix F (hs _ hx) (through_trans F R.persistent (π.up _)
      (through_trans F R.persistent le (π.down _)))⟩

/-- A single bound works simultaneously for a family of Boolean values
on arbitrarily many (fewer than θ) bits. Every later prefix reads it.
Equality here is pointwise forcing equivalence, not an evaluation in
one fixed generic filter. -/
theorem name_local (reg : θ.IsRegular) (lt : ℵ₀ < θ) (cc : CC F θ.ord θ)
    {T : Presentation F θ.ord} (hi : #I < θ) (x : I → Value (Cond F T)) :
    ∃ b < θ.ord, ∀ β ≥ b, β ≤ θ.ord → ∀ S : Presentation F β,
      ∀ π : Restriction T S, ∃ y : I → Value (Cond F S),
        ∀ i p, (x i).atCond p ↔ (y i).atCond (π.map.proj p) := by
  choose s anti eq using fun i => positive (x i)
  obtain ⟨b,hb,all⟩ := bounded_names F reg lt cc hi
    (fun i (a : s i) => a.val.plan) (fun i a => a.val.good)
    (fun i a b ne h => anti i a.property b.property
      (fun e => ne (Subtype.ext e)) (compatible_iff.mpr h))
  refine ⟨b,hb,?_⟩
  intro β hβ _ S π
  refine ⟨fun i => readSet (π.map.proj '' s i),?_⟩
  intro i p
  rw [← eq i]
  exact π.read _ (fun a ha => include_prefix F hβ (all i ⟨a,ha⟩)) p

/-- The size of the Boolean alphabet required at any prefix. This
estimate uses no pre-existing enumeration of ladder interpretations. -/
theorem alphabet (reg : θ.IsRegular) (lt : ℵ₀ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (shape : ShapeBounds F θ)
    (levels : ∀ k < θ.ord, Lists τ (F.H k)) (labels : Lists τ (Set.univ : Set L))
    (hF : Persistent F) (ha : α ≤ θ.ord) (cc : CC F α θ) :
    ∃ R : Presentation F α, #(Cond F R) ≤ τ ∧
      ∀ (I : Type), #I < θ → #(I → Value (Cond F R)) ≤ τ := by
  obtain ⟨R,hR⟩ := present hF (plan_bound F reg lt le (pow _ lt) shape levels labels ha)
  exact ⟨R,hR,fun _ hi => names_bound (lt.le.trans le) le pow hR (R.chain cc) hi⟩

theorem weaker_cc (le : κ ≤ θ) (cc : CC F α κ) : CC F α θ :=
  fun _ hi => cc _ (le.trans hi)

/-- Allocate distinct designated paths to pairs of stage and slot.
Every Boolean name is represented in every sufficiently late block,
including names first given in the final forcing. -/
theorem schedule {Path : Type} (paths : τ ≤ #Path)
    (reg : θ.IsRegular) (lt : ℵ₀ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (cc : CC F θ.ord θ)
    {T : Presentation F θ.ord}
    (R : ∀ i : Index θ, Presentation F i.toOrd.val)
    (sz : ∀ i, #(Cond F (R i)) ≤ τ)
    (chain : ∀ i : Index θ, CC F i.toOrd.val θ)
    (hi : #I < θ) :
    ∃ (slot : Index θ × Index τ ↪ Path)
      (book : ∀ j : Index θ, Index τ → I → Value (Cond F (R j))),
      ∀ x : I → Value (Cond F T), ∃ b < θ.ord, ∀ j : Index θ, b ≤ j.toOrd.val →
        ∀ π : Restriction T (R j), ∃ k : Index τ, ∃ p : Path, slot (j,k) = p ∧
          ∀ i q, (x i).atCond q ↔ (book j k i).atCond (π.map.proj q) := by
  have inf := lt.le.trans le
  have sm := prod inf ((mk_ord_toType θ).le.trans le) (mk_ord_toType τ).le
  obtain ⟨slot⟩ := (le_def _ _).mp (sm.trans paths)
  have books (j : Index θ) :
      ∃ e : Index τ → I → Value (Cond F (R j)), Function.Surjective e := by
    have n := names_bound inf le pow (sz j) ((R j).chain (chain j)) hi
    obtain ⟨f⟩ := (le_def _ _).mp (n.trans (mk_ord_toType τ).ge)
    exact ⟨Function.invFun f,(Function.leftInverse_invFun f.injective).surjective⟩
  choose book onto using books
  refine ⟨slot,book,?_⟩
  intro x
  obtain ⟨b,hb,h⟩ := name_local reg lt cc hi x
  refine ⟨b,hb,?_⟩
  intro j hj π
  obtain ⟨y,eq⟩ := h _ hj j.toOrd.property.le _ π
  obtain ⟨k,rfl⟩ := onto j y
  exact ⟨k,_,rfl,eq⟩

end
end Moore.Iteration

