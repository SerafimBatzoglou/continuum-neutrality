import Neutral.Closure

/-! A single countable-valued operation on each tower history.
Closing the next model under that operation implies the reflection
property needed by the tower induction. -/
namespace Neutral.ListStep.Closure
open Moore Moore.Reading Moore.Iteration.Skolem Set
open scoped Classical
noncomputable section
variable {C : LadderTable} {g : GoodLadder C} {X : Stream}

structure Hull (g : GoodLadder C) (X : Stream) where
  mem : Set (Token g X)
  count : mem.Countable
  closed : Closed strong mem
  univ : ds Set.univ ∈ mem
  base : ∃ p, cond p ∈ mem

namespace Hull
variable (H : Hull g X)

theorem height_exists : ∃ δ, AtLimit δ ∧ ∀ i, idx i ∈ H.mem ↔ i < δ := by
  obtain ⟨p,m⟩ := H.base
  exact cut H.count (closed_union.mp H.closed).1 m

def height := H.height_exists.choose

theorem limit : AtLimit H.height := H.height_exists.choose_spec.1

theorem seen (i) : idx i ∈ H.mem ↔ i < H.height := H.height_exists.choose_spec.2 i

def requests : Set (Set (Condition g X)) := {E | ds E ∈ H.mem ∧ dense E}

theorem listing : ∃ D : ℕ → Set (Condition g X), H.requests = range D :=
  ((H.count.preimage inj_ds).mono (show H.requests ⊆ ds ⁻¹' H.mem from
    fun _ h => h.1)).exists_eq_range
      ⟨Set.univ,H.univ,fun p => ⟨p,le_rfl,mem_univ p⟩⟩

def entries := H.listing.choose

theorem has (n : ℕ) : H.entries n ∈ H.requests :=
  H.listing.choose_spec.symm ▸ mem_range_self _

theorem index {E} (e : ds E ∈ H.mem) (d : dense E) : ∃ n, H.entries n = E :=
  mem_range.mp (H.listing.choose_spec ▸ (show E ∈ H.requests from ⟨e,d⟩))

def model : Model g X H.height :=
  ⟨cond ⁻¹' H.mem,H.entries,fun _ m n _ l =>
    inner H.closed H.seen m (H.has n).1 (H.has n).2 l⟩

abbrev known := ↥(cond ⁻¹' H.mem)

instance : Countable H.known := (H.count.preimage inj_cond).to_subtype

end Hull

variable (H : I → Hull g X) (j : I)
abbrev Changes (δ : I) := Finset (Iio δ × Piece)
abbrev Request := Σ i : Iic j, (H i.val).known × Changes (H j).height

instance : Countable (Request H j) := by
  have : Countable (Iic j) := (Branches.segment_countable _).to_subtype
  have : Countable (Iio (H j).height) := (Branches.initial_countable _).to_subtype
  unfold Request Changes
  infer_instance

def Fits (r : Request H j) (q : Condition g X) : Prop :=
  q ≤ r.2.1.val ∧ q.top = (H j).height ∧
    (∀ a ∈ r.2.2, q.words a.1.val = a.2) ∧
    ∀ k, r.1.val ≤ k → k ≤ j → Meets (H k).model q.words

def chooseResponse (r : Request H j) : Condition g X :=
  if h : ∃ q, Fits H j r q then h.choose else r.2.1.val

def historySet : Set (Token g X) :=
  insert (idx (H j).height) (range fun r => cond (chooseResponse H j r))

theorem historySet_countable : (historySet H j).Countable := (countable_range _).insert _

theorem past_only {H H' : I → Hull g X} (h : ∀ k ≤ j, H k = H' k) :
    historySet H j = historySet H' j := by
  have same {A B : I → Hull g X} (e : ∀ i ≤ j, A i = B i) :
      ∀ q, q ∈ historySet A j → q ∈ historySet B j := by
    intro q m
    rcases m with rfl|⟨⟨⟨i,l⟩,p,F⟩,rfl⟩
    · rw [e j le_rfl]; exact mem_insert _ _
    let p' : (B i).known := ⟨p.val,by rw [← e i l]; exact p.property⟩
    let F' : Changes (B j).height :=
      F.image (fun a => (⟨a.1.val,by rw [← e j le_rfl]; exact a.1.property⟩,a.2))
    let r : Request A j := ⟨⟨i,l⟩,p,F⟩
    let r' : Request B j := ⟨⟨i,l⟩,p',F'⟩
    have eq : Fits A j r = Fits B j r' := by
      funext u
      apply propext
      simp only [Fits,r,r',p',F',Finset.forall_mem_image,e j le_rfl]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun k => forall_congr' fun _ => forall_congr' fun m => by rw [e k m]
    refine Or.inr ⟨r',?_⟩
    change cond (chooseResponse B j r') = cond (chooseResponse A j r)
    unfold chooseResponse
    rw [eq]
  exact Set.ext fun _ => ⟨same h _,same (fun k l => (h k l).symm) _⟩

end
end Neutral.ListStep.Closure
