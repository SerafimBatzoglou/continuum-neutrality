import Neutral.Tower
import Moore.HullAmbient
import Moore.SmallPFA
/-! Explicit countable closure operations for the single-model master.
These are ordinary small structures, with no reflection hypothesis. -/
namespace Neutral.ListStep.Closure
open Moore Moore.Reading Moore.Iteration.Skolem Set
open scoped Classical
noncomputable section

variable {C : LadderTable} {g : GoodLadder C} {X : Stream}
abbrev Token (g : GoodLadder C) (X : Stream) := I ⊕ Condition g X ⊕ Set (Condition g X)
def idx (i : I) : Token g X := .inl i
def cond (p : Condition g X) : Token g X := .inr (.inl p)
def ds (s : Set (Condition g X)) : Token g X := .inr (.inr s)

theorem inj_idx : Function.Injective (idx (g := g) (X := X)) := fun _ _ => Sum.inl.inj
theorem inj_cond : Function.Injective (cond (g := g) (X := X)) :=
  fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
theorem inj_ds : Function.Injective (ds (g := g) (X := X)) :=
  fun _ _ e => Sum.inr.inj (Sum.inr.inj e)

def dense (s : Set (Condition g X)) := ∀ p, ∃ q ≤ p, q ∈ s
def into (p : Condition g X) (s : Set (Condition g X)) : Condition g X :=
  if h : dense s then (h p).choose else p
def lengthen (p : Condition g X) (i : I) : Condition g X :=
  (extend p (max p.top (Tower.next i)) (le_max_left ..)).choose

def edit (p : Condition g X) (i : I) (w : Piece) : Condition g X where
  top := p.top
  words := Function.update p.words i w
  valid := finite_changes p (finite_singleton i)
    (fun j hj => Function.update_of_ne (show j ≠ i from hj) _ _)

def basic : Rule (Token g X)
  | [.inl i] => ⟨idx '' Iio (Tower.next i),
      (Branches.initial_countable _).image _⟩
  | [.inr (.inl p)] => ⟨{idx p.top},countable_singleton _⟩
  | [.inr (.inl p),.inl i] =>
      ⟨insert (cond (lengthen p i)) (range fun w => cond (edit p i w)),
        (countable_range _).insert _⟩
  | [.inr (.inl p),.inr (.inr s)] => ⟨{cond (into p s)},countable_singleton _⟩
  | [.inl i,.inl _] => ⟨{idx (Tower.next i)},countable_singleton _⟩
  | _ => ⟨∅,countable_empty⟩

variable {M : Set (Token g X)}

theorem initial (cl : Closed basic M) {i : I} (h : idx i ∈ M) {j : I} (l : j ≤ i) :
    idx j ∈ M :=
  cl [idx i] (by simpa using h) ⟨j,l.trans_lt (Tower.next_high _),rfl⟩

theorem successor (cl : Closed basic M) {i : I} (h : idx i ∈ M) : idx (Tower.next i) ∈ M :=
  cl [idx i,idx i] (by simpa using h) (mem_singleton _)

theorem top_mem (cl : Closed basic M) {p : Condition g X} (h : cond p ∈ M) :
    idx p.top ∈ M := cl [cond p] (by simpa using h) (mem_singleton _)

theorem cut (c : M.Countable) (cl : Closed basic M) {p : Condition g X} (h : cond p ∈ M) :
    ∃ δ, AtLimit δ ∧ ∀ i, idx i ∈ M ↔ i < δ := by
  obtain ⟨b,hb⟩ := Reading.bound (c.preimage inj_idx)
  obtain ⟨δ,hd,least⟩ := wellFounded_lt.has_min {i | idx i ∉ M}
    ⟨b,fun m => lt_irrefl _ (hb _ m)⟩
  have e (i) : idx i ∈ M ↔ i < δ :=
    ⟨fun x => lt_of_not_ge fun l => hd (initial cl x l),
      fun l => by_contra fun a => least i a l⟩
  exact ⟨δ,Check.limit_iff.mp ⟨⟨_,(e _).mp (top_mem cl h)⟩,
    fun i l => ⟨_,Tower.next_high i,(e _).mp (successor cl ((e _).mpr l))⟩⟩,e⟩

theorem finite_closed (cl : Closed basic M) {q : Condition g X} (mq : cond q ∈ M)
    (t : Condition g X) (ht : t.top = q.top) {F : Set I} (fin : F.Finite)
    (same : ∀ i < q.top, i ∉ F → q.words i = t.words i) :
    ∃ r, cond r ∈ M ∧ r.top = t.top ∧ Below t r.words := by
  induction F, fin using Set.Finite.induction_on generalizing q with
  | empty =>
    exact ⟨q,mq,ht.symm,fun i l => same i (l.trans_eq ht) (notMem_empty _)⟩
  | @insert i F hi hf ih =>
    by_cases a : i < q.top
    · have mi := initial cl (top_mem cl mq) a.le
      let r := edit q i (t.words i)
      have mr : cond r ∈ M :=
        cl [cond q,idx i] (by simp [mq,mi]) (Or.inr ⟨_,rfl⟩)
      apply ih (q := r) mr ht
      intro j l z
      by_cases e : j = i
      · subst j; simp [r,edit]
      · simpa [r,edit,e] using same j l (by simp [z,e])
    · exact ih mq ht (fun j l z => same j l (by
        have ne : j ≠ i := fun e => a (e ▸ l)
        simp [ne,z]))

def span (l : List (Token g X)) := hull basic {x | x ∈ l}

theorem span_small (l : List (Token g X)) : (span l).Countable :=
  countable _ (l.finite_toSet.countable)

def cap (l : List (Token g X)) : I :=
  (Reading.bound ((span_small l).preimage inj_idx)).choose

def strong : Rule (Token g X) :=
  together basic (fun l => ⟨{idx (cap l)},countable_singleton _⟩)

theorem inner (cl : Closed strong M) {δ : I} (e : ∀ i, idx i ∈ M ↔ i < δ)
    {p : Condition g X} (mp : cond p ∈ M) {E : Set (Condition g X)}
    (me : ds E ∈ M) (d : dense E) {α : I} (lt : α < δ) :
    Nonempty (Inner (cond ⁻¹' M) δ E p α) := by
  let l := [cond p,ds E,idx α]
  have sub : ∀ x ∈ l, x ∈ M := by simp [l,mp,me,(e _).mpr lt]
  have capM : cap l < δ := (e _).mp ((closed_union.mp cl).2 l sub (mem_singleton _))
  let L := span l
  have inL : {x | x ∈ l} ⊆ L := contains _ _
  have pL : cond p ∈ L := inL (by simp [l])
  have eL : ds E ∈ L := inL (by simp [l])
  have clL : Closed basic L := closed_hull _ _
  obtain ⟨ν,hν,r⟩ := cut (span_small l) clL pL
  have le : ν ≤ cap l := le_of_not_gt (fun h => lt_irrefl _
    ((Reading.bound ((span_small l).preimage inj_idx)).choose_spec _ ((r _).mpr h)))
  have subL : L ⊆ M := hull_le (closed_union.mp cl).1 (fun x h => sub x h)
  refine ⟨⟨ν,hν,le.trans_lt capM,(r _).mp (inL (by simp [l])),cond ⁻¹' L,
    fun _ h => subL h,pL,fun _ h => (r _).mp (top_mem clL h),?_,?_,?_⟩⟩
  · intro q hq β hβ
    have u : cond q ∈ L := hq
    have v : idx β ∈ L := (r β).mpr hβ
    have m : cond (lengthen q β) ∈ L :=
      clL [cond q,idx β] (by simp [u,v]) (Or.inl rfl)
    have spec := (extend q (max q.top (Tower.next β)) (le_max_left ..)).choose_spec
    exact ⟨lengthen q β,m,spec.1,(Tower.next_high β).trans_le
      ((le_max_right _ _).trans_eq spec.2.symm)⟩
  · intro q hq t ht fin
    exact finite_closed clL hq t ht fin (fun i hi h => by_contra fun n => h ⟨hi,Ne.symm n⟩)
  · intro q hq
    have u : cond q ∈ L := hq
    have m : cond (into q E) ∈ L :=
      clL [cond q,ds E] (by simp [u,eL]) (mem_singleton _)
    refine ⟨into q E,m,?_⟩
    rw [into,dite_eq_left d]; exact (d q).choose_spec

theorem proper (g : GoodLadder C) (X : Stream) : PhiTree.Proper (Condition g X) := by
  refine ⟨Token g X,cond,ds,fun s => advance strong (↑s : Set (Token g X)),inj_cond,
    fun s => advance_countable _ s.finite_toSet.countable,?_⟩
  intro M c closed p mp
  have cl : Closed strong M := by
    intro l h
    have a : (l.toFinset : Set (Token g X)) ⊆ M := fun _ t => h _ (List.mem_toFinset.mp t)
    exact (added strong (s := (l.toFinset : Set (Token g X))) (l := l)
      (fun _ t => List.mem_toFinset.mpr t)).trans (closed _ a)
  obtain ⟨δ,hδ,e⟩ := cut c (closed_union.mp cl).1 mp
  let A := {E | ds E ∈ M ∧ dense E}
  have small : A.Countable := (c.preimage inj_ds).mono (fun _ h => h.1)
  by_cases h : A.Nonempty
  · obtain ⟨D,hd⟩ := small.exists_eq_range h
    have mem (n) : D n ∈ A := hd.symm ▸ mem_range_self n
    let N : Model g X δ :=
      ⟨cond ⁻¹' M,D,fun q m n _ l => inner cl e m (mem n).1 (mem n).2 l⟩
    obtain ⟨q,l,t,_,k⟩ := single N hδ (p := p) mp finite_empty
      (w := p.words) (fun _ a => a.elim)
    refine ⟨q,l,?_⟩
    intro E m d r b
    obtain ⟨n,rfl⟩ := mem_range.mp (hd ▸ (show E ∈ A from ⟨m,d⟩))
    obtain ⟨s,ms,es,low,below⟩ := k n
    have le : q ≤ s := ⟨low.le.trans_eq t.symm,below⟩
    exact ⟨s,es,ms,r,le_rfl,b.trans le⟩
  · exact ⟨p,le_rfl,fun E m d => (h ⟨E,m,d⟩).elim⟩

theorem empty (g : GoodLadder C) (X : Stream) : Nonempty (Condition g X) := by
  let zero := Check.index 0
  have z : zero.toOrd.val = 0 := Check.index_val (Ordinal.omega_pos _)
  refine ⟨⟨zero,fun _ => piece (fun _ => false) 0,?_⟩⟩
  intro δ lt l
  have b : δ.toOrd.val ≤ 0 :=
    (show δ.toOrd.val ≤ zero.toOrd.val from Ordinal.ToType.mk.symm.monotone lt).trans_eq z
  exact (l.pos.not_ge b).elim

theorem pfa_lists (h : PhiTree.PFA) : U := by
  intro C g X
  obtain ⟨p⟩ := empty g X
  let D : I → Set (Condition g X) := fun i => {q | i < q.top}
  have d (i : I) (x : Condition g X) (_ : x ≤ p) : ∃ y ≤ x, y ∈ D i := by
    obtain ⟨q,l,e⟩ := extend x (max x.top (Tower.next i)) (le_max_left ..)
    exact ⟨q,l,(Tower.next_high i).trans_le ((le_max_right ..).trans_eq e.symm)⟩
  obtain ⟨G,_,dir,_,hit⟩ := h _ (proper g X) p I Branches.level_card.le D d
  obtain ⟨f,z,ok,_⟩ := generic_union G dir hit
  exact ⟨f,z,ok⟩

end
end Neutral.ListStep.Closure
