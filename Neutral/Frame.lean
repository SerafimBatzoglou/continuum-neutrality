import Neutral.Response
/-! A single countable-valued closure rule for arbitrary compact tests. -/
namespace Neutral.Compact.Frame
open Moore Moore.Reading Moore.Game Ordinal Set Moore.Iteration.Skolem
open scoped Classical
noncomputable section
variable {a b c : O} {K : Cuts a b c} {R : Request}

abbrev Token (R : Request) (K : Cuts a b c) :=
  c.ToType ⊕ Condition R K ⊕ Set (Condition R K)
def pt (x : c.ToType) : Token R K := .inl x
def cp (p : Condition R K) : Token R K := .inr (.inl p)
def ds (E : Set (Condition R K)) : Token R K := .inr (.inr E)
def zero (K : Cuts a b c) := up K.mu.le Syntax.firstLimit
def atom : Token R K → Option c.ToType
  | .inl x => some x
  | _ => none
def args (l : List (Token R K)) := (l.filterMap atom).toFinset

theorem args_points (g : Finset c.ToType) :
    args (R := R) (K := K) (g.toList.map pt) = g := by
  have eq (l : List c.ToType) :
      (l.map (pt (R := R) (K := K))).filterMap atom = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.filterMap_cons,ih,pt,atom]
  simp only [args,eq,Finset.toList_toFinset]

def rule : Rule (Token R K)
  | [] => ⟨{pt (zero K), ds univ}, by simp⟩
  | [.inl x] => ⟨pt '' predecessors K x,(pred_count _).image _⟩
  | [.inr (.inl p)] => ⟨pt '' p.last,(p.shape _ le_rfl).small.image _⟩
  | .inr (.inl p) :: .inr (.inr E) :: .inl x :: l =>
    ⟨insert (cp (respond p E x (args l)).q) (pt '' (Reply.serve p E x).choose (args l)),
      (((Reply.serve p E x).choose_spec.1 _).image _).insert _⟩
  | _ => ⟨∅,countable_empty⟩

def points (M : Set (Token R K)) : Set c.ToType := pt ⁻¹' M
variable {M : Set (Token R K)} (cl : Closed rule M)
include cl

theorem base : zero K ∈ points M ∧ ds univ ∈ M :=
  ⟨cl [] (by simp) (by exact mem_insert _ _),cl [] (by simp) (by exact .inr (mem_singleton _))⟩

theorem shape (s : M.Countable) : Shape (points M) := by
  have small : (points M).Countable := s.preimage (fun _ _ h => Sum.inl.inj h)
  refine ⟨small,pred_down (K := K) small ?_⟩
  intro x h y m
  exact cl [pt x] (by simpa using (show pt x ∈ M from h)) ⟨y,m,rfl⟩

theorem contained {p : Condition R K} (m : cp p ∈ M) : p.last ⊆ points M :=
  fun x hx => cl [cp p] (by simpa using m) ⟨x,hx,rfl⟩

theorem closed {p : Condition R K} {E : Set (Condition R K)} {x : c.ToType}
    (m : cp p ∈ M) (d : ds E ∈ M) (h : x ∈ points M)
    {g : Finset c.ToType} (t : ↑g ⊆ points M) :
    cp (respond p E x g).q ∈ M ∧ (Reply.serve p E x).choose g ⊆ points M := by
  let l := g.toList.map (pt (R := R) (K := K))
  have hm : ∀ i ∈ cp p :: ds E :: pt x :: l, i ∈ M := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|k
    · exact m
    · exact d
    · exact h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k
    exact t (Finset.mem_toList.mp hy)
  have u := cl _ hm
  change insert (cp (respond p E x (args l)).q)
    (pt '' (Reply.serve p E x).choose (args l)) ⊆ M at u
  rw [show args l = g from args_points g] at u
  exact ⟨u (mem_insert _ _),fun i e => u (.inr ⟨i,e,rfl⟩)⟩

theorem ahead {p : Condition R K} (m : cp p ∈ M) : Ahead a b p.last (points M) := by
  obtain ⟨x,d⟩ := base cl
  let r := respond p univ (zero K) ∅
  have mq := (closed cl m d x (g := ∅) (by simp)).1
  have h := r.q.strict _ le_rfl p.top r.bigger
  rw [r.extendsP.2 _ le_rfl] at h
  exact h.widen (contained cl mq)

theorem step (s : M.Countable) {p : Condition R K} {E : Set (Condition R K)}
    {x : c.ToType} (m : cp p ∈ M) (d : ds E ∈ M) (h : x ∈ points M) (n : ℕ) :
    ∃ q : Condition R K, cp q ∈ M ∧ q ≤ p ∧ p.top < q.top ∧ (dense E → q ∈ E) ∧
      x ∈ q.last ∧ ∀ i ≤ q.top, p.top < i → R.test K (points M) n (q.F i) := by
  obtain ⟨g,k,z⟩ := (Reply.serve p E x).choose_spec.2 _ (shape cl s).initial
    (fun _ t => (closed cl m d h t).2) n
  let r := respond p E x g
  exact ⟨r.q,(closed cl m d h k).1,r.extendsP,r.bigger,r.hit,
    r.added _ le_rfl r.bigger (mem_insert _ _),z⟩

theorem master (s : M.Countable) {p : Condition R K} (m : cp p ∈ M) :
    ∃ q ≤ p, ∀ E : Set (Condition R K), ds E ∈ M → dense E → ∃ r ∈ E, cp r ∈ M ∧ q ≤ r := by
  have small : (ds ⁻¹' M).Countable := s.preimage (fun _ _ e => Sum.inr.inj (Sum.inr.inj e))
  obtain ⟨E,hE⟩ := small.exists_eq_range ⟨univ,(base cl).2⟩
  obtain ⟨x,hx⟩ := (shape cl s).small.exists_eq_range ⟨zero K,(base cl).1⟩
  have d (n) : ds (E n) ∈ M := (show E n ∈ ds ⁻¹' M by rw [hE]; exact mem_range_self n)
  have y (n) : x n ∈ points M := by rw [hx]; exact mem_range_self n
  let B := {r : Condition R K // cp r ∈ M}
  let aux := fun n (b : B) => step cl s b.property (d n) (y n) n
  let U : ℕ → B := Nat.rec ⟨p,m⟩ (fun n b => ⟨(aux n b).choose,(aux n b).choose_spec.1⟩)
  let P : ℕ → Condition R K := fun n => (U n).val
  have act (n) : P (n+1) ≤ P n ∧ (P n).top < (P (n+1)).top ∧
      (dense (E n) → P (n+1) ∈ E n) ∧ x n ∈ (P (n+1)).last ∧
      ∀ i ≤ (P (n+1)).top, (P n).top < i → R.test K (points M) n ((P (n+1)).F i) :=
    (aux n (U n)).choose_spec.2
  have run : Run P (points M) := by
    refine ⟨fun n => (act n).1,fun n => (act n).2.1,fun n => ahead cl (U n).property,
      ?_,fun n => (act n).2.2.2.2⟩
    rw [hx]
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,(act n).2.2.2.1⟩
  obtain ⟨q,h⟩ := run.fuse (shape cl s)
  refine ⟨q,h 0,?_⟩
  intro D mem den
  obtain ⟨n,rfl⟩ := mem_range.mp (hE ▸ (show D ∈ ds ⁻¹' M from mem))
  exact ⟨P (n+1),(act n).2.2.1 den,(U (n+1)).property,h (n+1)⟩

omit cl in
theorem proper (R : Request) (K : Cuts a b c) : PhiTree.Proper (Condition R K) := by
  refine ⟨Token R K,cp,ds,fun s => advance rule (↑s : Set (Token R K)),
    fun _ _ e => Sum.inl.inj (Sum.inr.inj e),
    fun s => advance_countable _ s.finite_toSet.countable,?_⟩
  intro M c closed p mp
  have cl : Closed rule M := by
    intro l h
    have a : (l.toFinset : Set (Token R K)) ⊆ M := fun _ t => h _ (List.mem_toFinset.mp t)
    exact (added rule (s := (l.toFinset : Set (Token R K))) (l := l)
      (fun _ t => List.mem_toFinset.mpr t)).trans (closed _ a)
  obtain ⟨q,l,b⟩ := master cl c mp
  refine ⟨q,l,?_⟩
  intro D h d r u
  obtain ⟨t,k,m,v⟩ := b D h d
  exact ⟨t,k,m,r,le_rfl,u.trans v⟩

end
end Neutral.Compact.Frame
