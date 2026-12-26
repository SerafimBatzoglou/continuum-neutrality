import PaperII.SemiInterval

/-! # A branching diagonal through a tower with no last row

At each node we resolve the starting cut for the current tower,
reflect an extension for one bounded block, and launch the next
node from a longer cut with the remaining expanded models. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}
variable {J : Type} [LinearOrder J] {M N : J → Model L} {j : J}

theorem number (c : (times U).Countable) :
    ∃ f : Stage θ → ℕ, ∀ n, {i ∈ times U | f i ≤ n}.Finite := by
  have : Countable (times U) := c.to_subtype
  obtain ⟨g,h⟩ := Countable.exists_injective_nat (times U)
  let f (i : Stage θ) := if e : i ∈ times U then g ⟨i,e⟩ else 0
  refine ⟨f,fun n => ?_⟩
  apply (((finite_Iic n).preimage h.injOn).image (fun x : times U => x.val)).subset
  intro i w
  exact ⟨⟨i,w.1⟩,by simpa only [f,dite_eq_left w.1,mem_preimage,mem_Iic] using w.2,rfl⟩

theorem find_cut (cl : Closed W (plans m) (groups m) (times m) (spans m))
    (ha' : Lower A) (ha : A ∈ spans m) (hb : B ∈ spans m) (h : ¬ B ⊆ A)
    (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (E : Set (Stage θ)) (fin : E.Finite) (e : E ⊆ B) (o : E ⊆ times m) :
    ∃ i ∈ times m, i ∈ B ∧ i ∉ A ∧ E ⊆ Iio i := by
  induction E,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i,m,k,n⟩ := cl.sample _ ha _ hb h
    exact ⟨i,m,k,n,empty_subset _⟩
  | @insert x E _ _ ih =>
    obtain ⟨i,t,b,a,r⟩ := ih ((subset_insert _ _).trans e) ((subset_insert _ _).trans o)
    by_cases u : x < i
    · exact ⟨i,t,b,a,insert_subset u r⟩
    obtain ⟨j,m,k,g⟩ := cl.above x (o (mem_insert _ _)) _ hb (lim x (e (mem_insert _ _)))
    have y := (le_of_not_gt u).trans_lt g
    exact ⟨j,m,k,fun z => a (ha' j z y),insert_subset g (r.trans (Iio_subset_Iio y.le))⟩

theorem higher (last : ∀ i : J, ∃ j, i < j) (f : ℕ → J) (j : J) (n : ℕ) :
    ∃ k, j < k ∧ ∀ i ≤ n, f i < k := by
  induction n with
  | zero =>
    obtain ⟨k,o⟩ := last (max j (f 0))
    exact ⟨k,(le_max_left _ _).trans_lt o,fun i h => (Nat.eq_zero_of_le_zero h).symm ▸
      (le_max_right _ _).trans_lt o⟩
  | succ n ih =>
    obtain ⟨k,o,v⟩ := ih
    obtain ⟨a,b⟩ := last (max k (f (n+1)))
    have s := (le_max_left _ _).trans_lt b
    refine ⟨a,o.trans s,?_⟩
    intro i h
    rcases lt_or_eq_of_le h with l|rfl
    · exact (v _ (Nat.le_of_lt_succ l)).trans s
    exact (le_max_right _ _).trans_lt b

structure Node (W : Run L) (T : MasterTest L) (B : Set (Stage θ)) (ok : Model L → Prop)
    (K : Knows (Cell L)) (U : Model L) (J : Type) [LinearOrder J] where
  M : J → Model L
  j : J
  A : Set (Stage θ)
  p : Whole L
  r : Whole L
  n : ℕ
  live : Active ok K U M j
  lower : Lower A
  inside : A ⊂ B
  ha : A ∈ spans (M j)
  hb : B ∈ spans (M j)
  hp : p ∈ plans (M j)
  good : GoodBase W T U M j A p r



namespace Node
variable {Z : Stage θ → ℕ} {H : ℕ → J} {x y : Node W T B ok K U J}

structure Transition (Z : Stage θ → ℕ) (H : ℕ → J) (x y : Node W T B ok K U J) : Prop where
  grows : x.A ⊆ y.A
  more : x.n < y.n
  prev : Le W x.A y.r x.r
  localize : Solo.Restricted x.A y.A (times U) y.r
  early : ∀ i ∈ B, Z i ≤ x.n → x.p.val i ≠ none → i ∈ y.A
  pass : ∀ k ≤ x.n, H k < y.j
  covers : Over W T (x.M '' Ico x.j y.j) B x.p (paste x.A y.r y.p)
  after : ∀ i ≥ y.j, Extends T (x.M i) (y.M i)

theorem advance [Countable J] [WellFoundedLT J] (f : Base W T D ok K U)
    (b : Lower B) (d : B ⊆ D) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, All W T (Iio i) ok K U) (prefixes : Earlier W T B ok K U J)
    (last : ∀ i : J, ∃ j, i < j)
    (fin : ∀ n, {i ∈ times U | Z i ≤ n}.Finite)
    (H : ℕ → J) (x : Node W T B ok K U J)
    (r : Whole L) (l : Le W x.A r x.r) :
    ∃ y, Transition Z H x y ∧ Le W x.A y.r r := by
  have g := x.good.below f.down l
  obtain ⟨t,m,N,v⟩ := f.expand x.live _ x.ha x.lower
    ⟨x.inside.1.trans d,fun e => x.inside.2 (d.trans e)⟩ _ _ g
  have h := g.below f.down m
  have u := (v.grows x.j le_rfl).1
  obtain ⟨k,y,w⟩ := higher last H x.j x.n
  have c := v.active
  obtain ⟨q,qn,e,a⟩ := f.piece prefixes c b d (u x.hb) (u x.ha) x.lower x.inside.1
    (u x.hp) h.1 h.2.1 v.fixed y
  let E := {i ∈ B | Z i ≤ x.n ∧ x.p.val i ≠ none}
  have cl := f.cl _ (c.good _ y.le)
  have n := c.mono x.j k le_rfl y.le
  have kn : E ⊆ times (N k) := fun _ o => cl.support x.p (n (u x.hp)) o.2.2
  have fs : E.Finite := (fin x.n).subset fun i o => ⟨c.sub k y.le (kn o),o.2.1⟩
  obtain ⟨i,tim,o,z,s⟩ := find_cut cl x.lower (n (u x.ha)) (n (u x.hb)) x.inside.2
    lim E fs (fun _ w => w.1) kn
  have low := before_missing x.lower z
  obtain ⟨r',eq,⟨p',g'⟩,ord,sup⟩ := ih i o N k (c.tail y.le) (cl.known _ tim)
    _ (n (u x.ha)) x.lower low _ qn t
    ⟨h.1,h.2.1.trans (e.le _ x.lower),
      fun j w => f.via _ (c.good _ (y.le.trans w)) _ _ (v.fixed _ (y.le.trans w)).master⟩
  let child : Node W T B ok K U J := {
    M := N, j := k, A := Iio i, p := q, r := r', n := x.n+1
    live := c.tail y.le, lower := lower_io i
    inside := ⟨b _ o,fun h => (lt_irrefl i) (h o)⟩
    ha := cl.known _ tim, hb := n (u x.hb), hp := qn
    good := ⟨ord,p',fun j l => g' _ ⟨j,l,rfl⟩⟩ }
  have lt := (eq.symm.le W x.lower).trans m
  refine ⟨child,⟨low,lt_add_one _,lt.trans l,sup,fun i a h k => s ⟨a,h,k⟩,w,?_,
    fun _ l => v.grows _ (y.le.trans l)⟩,lt⟩
  have eq' : paste x.A child.r child.p = paste x.A t q := by
    apply Plan.ext
    funext j
    by_cases k : j ∈ x.A
    · exact (ite_eq_left k).trans ((eq _ k).symm.trans (ite_eq_left k).symm)
    exact (ite_eq_right k).trans (ite_eq_right k).symm
  rw [eq']
  exact ⟨a.1,by
    rintro _ ⟨j,h,rfl⟩
    exact (v.grows j h.1).2 _ _ (a.2 _ ⟨j,h,rfl⟩)⟩

end Node

theorem Base.limit [Countable J] [WellFoundedLT J] (f : Base W T D ok K U)
    (b : Lower B) (d : B ⊆ D) (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, All W T (Iio i) ok K U) (prefixes : Earlier W T B ok K U J)
    (last : ∀ i : J, ∃ j, i < j) :
    Result W T B ok K U M j := by
  intro c hb A ha a ab p hp r h
  by_cases e : B ⊆ A
  · obtain rfl := Subset.antisymm ab e
    refine ⟨r,fun _ _ => rfl,⟨h.2.1,?_⟩,h.1,fun _ k u => (u k).elim⟩
    rintro _ ⟨i,k,rfl⟩
    exact h.2.2 i k
  have cl := f.cl _ f.outer
  obtain ⟨Z,fin⟩ := number cl.points
  obtain ⟨H,ran⟩ := (countable_univ : (univ : Set J).Countable).exists_eq_range ⟨j,trivial⟩
  let G : Branching.Process W B (Node W T B ok K U J) := {
    cut := Node.A
    start := Node.r
    goal := Node.p
    depth := Node.n
    need := fun x k w => x.j ≤ H k → T (x.M (H k)) B w
    next := Node.Transition Z H
    times := times U
    small := cl.points
    number := Z
    low := Node.lower
    sub := fun x => x.inside.1
    init := fun x => x.good.2.1
    grow := fun l => l.grows
    more := fun l => l.more
    prev := fun l => l.prev
    localize := fun l => l.localize
    early := fun l => l.early
    shrink := fun l => l.covers.1
    meet := fun {_ _} l k m _ u v =>
      f.down (l.covers.2 _ ⟨_,⟨v,l.pass k m⟩,rfl⟩) u
    inherit := by
      intro x y l k w u z v
      rcases lt_or_ge (H k) y.j with t|t
      · exact f.down (l.covers.2 _ ⟨_,⟨v,t⟩,rfl⟩) u
      exact (l.after _ t).2 _ _ (z t)
    regular := by
      intro x k w l z
      apply f.dense
      intro v t
      obtain ⟨a,m,o⟩ := l v t
      exact ⟨a,m,o z⟩
    progress := Node.advance f b d lim ih prefixes last fin H }
  have sub := c.sub _ le_rfl
  apply f.finish _ (c.known _ le_rfl).1 _ (sub ha) _ (sub hb) a b ab d _ (sub hp) r h.1 h.2.1
  intro t l
  let x : Node W T B ok K U J :=
    ⟨M,j,A,p,t,0,c,a,⟨ab,e⟩,ha,hb,hp,h.below f.down l⟩
  obtain ⟨q,w,k,y⟩ := Branching.fusion G (fun i m => f.cd _ (d m)) b x
  refine ⟨t,Le.self _ _ _,q,w,k,?_⟩
  rintro _ ⟨i,m,rfl⟩
  obtain ⟨n,rfl⟩ := mem_range.mp (show i ∈ range H by rw [← ran]; exact mem_univ _)
  exact y n m

theorem Base.all (f : Base W T D ok K U) (b : Lower B) (d : B ⊆ D) :
    All W T B ok K U := by
  have build (A) (u : A ⊆ B) (a : Lower A)
      (ih : ∀ i ∈ A, All W T (Iio i) ok K U) : All W T A ok K U := by
    by_cases h : ∀ i ∈ A, ∃ j ∈ A, i < j
    · apply assemble
      intro J _ _ _ prefixes M j
      by_cases last : ∀ i : J, ∃ j, i < j
      · exact f.limit a (u.trans d) h ih prefixes last
      push Not at last
      obtain ⟨k,g⟩ := last
      exact f.last prefixes a (u.trans d) k g
    push Not at h
    obtain ⟨i,m,g⟩ := h
    have e : A = Iic i := by
      apply Subset.antisymm (fun j l => g j l)
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a i m k
      exact m
    subst A
    exact f.succ (u.trans d) (ih i m)
  apply build B Subset.rfl b
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    exact build _ (b i m) (lower_io _) (fun j l => ih j l (b i m l))

end Outer

end
end PaperII.Towers
