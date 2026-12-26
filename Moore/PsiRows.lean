import Moore.PsiEnumeration
import Moore.GroundPlatform

/-!
# Generic rows, bounded ladders, and local certificates

At each selected index a single ground row decides all of its graph
entries. On a sufficiently late pair the finite pins on the four
ladders certify the entire oscillation comparison.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}
open Cardinal Set Moore.Reading
open Continuum (Index)
universe u

def SoundMark (C : Iteration.Table P) (p : P) (m : Reading.Mark) :=
  ∀ d, ∀ h : d < ω₁, Order.IsSuccLimit d → ∀ n x, m d n x →
    ∃ y : Iteration.Mu, point y = x ∧ (C (index h,n,y)).atCond p

structure ProperPair {c : O} (a b : O) (hc : ω₁ < c) (X Y : Set c.ToType)
    (u : Moore.Word) (C : Iteration.Table P) (p : P) : Prop where
  first : Order.IsSuccLimit (otp Y a)
  second : Order.IsSuccLimit (otp Y b)
  last : Order.IsSuccLimit (otp Y c)
  pins : ∃ m, SoundMark C p m ∧ Mark.Yes m a b hc X Y u

structure Series (P : Type) [Preorder P] (X : Type u) (a b c : O) (K : Key)
    (C : Iteration.Table P) where
  hc : ω₁ < c
  stream : Sequence P X
  node : X → Set c.ToType
  chart : X → Check.Chart c
  word : X → Moore.Word
  enum : X → ℕ → Level
  good : ∀ x, Check.Correct a b (node x) (chart x)
  height : ∀ x, (chart x).mu = stream.ht x
  limit : ∀ x, Order.IsSuccLimit (lv (stream.ht x))
  pres : ∀ x, Check.Presentation (stream.ht x) (word x) K (enum x)
  mono : ∀ {i j p x y}, stream.pick i p x → stream.pick j p y → i < j → node x ⊆ node y
  cover : ∀ p z, ∃ q ≤ p, ∃ i x, stream.pick i q x ∧ z ∈ node x
  cont : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∀ z ∈ node y, ∃ q ≤ p, ∃ i < δ, ∃ x, stream.pick i q x ∧ z ∈ node x
  tail : ∀ {δ p y}, Reading.Limit δ → stream.pick δ p y →
    ∃ q ≤ p, ∃ t < δ, ∀ r ≤ q, ∀ i < δ, t < i → ∀ x, stream.pick i r x →
      ProperPair a b hc (node x) (node y) (word y) C r

namespace Series
variable {X : Type u} {a b c : O} {K : Key} {C : Iteration.Table P} (R : Series P X a b c K C)
    {i j : Level} {x y : X}

theorem row_limit (y : X) : Order.IsSuccLimit (otp (R.node y) ω₁) := by
  rw [(R.good y).mu.length,R.height]
  exact R.limit y

theorem predecessor (s : R.stream.pick i p x) (t : R.stream.pick j p y)
    (lt : i < j) : R.node x ⊆ R.node y := R.mono s t lt

end Series

namespace Arrange
open Moore.Iteration
open Moore.Coding.Data.Bounds (PlanData)
open Moore.Coding (Data)
open Continuum.StationaryName (RegularIn)
open Continuum.BooleanTest (pull)

variable {A : Type u} {θ τ : Cardinal.{0}} {T : Template} {M : Coding.Data A T θ τ}
    {U : Presentation M.order θ.ord} {j : Index θ}

structure Frame (U : Presentation M.order θ.ord) (j : Index θ) : Prop where
  regular : RegularIn ℵ₁ (Cond _ U)
  rich : Rich M.order θ.ord
  facts : Coding.Data.Facts M j.toOrd.val {x | M.shape (Delivery.level j) x}
  stamp : ∀ z : (M.cuts j.toOrd.val).c.ToType,
    M.frame.obj z.toOrd.val ∈ M.frame.H (Delivery.level j)

abbrev Carrier (M : Coding.Data A T θ τ) (j : Index θ) :=
  {x : Set A // M.shape (Delivery.level j) x}

variable (F : Frame U j)
variable {x y : Carrier M j} {p q : Cond _ U}
local notation "J" => Delivery.level j
local notation "ι" => j.toOrd.val

def occurs (p : Cond _ U) (x : Carrier M j) := x.val ∈ M.frame.nodes p.plan.gens J

theorem shaped {x : Set A} (h : x ∈ M.frame.nodes p.plan.gens J) : M.shape J x := by
  obtain ⟨g,m,k,rfl⟩ := h
  exact (p.good.gen _ m).2.2.2.2 _ k

theorem occurs_down (l : q ≤ p) (h : occurs p x) : occurs q x :=
  (l J (Order.succ_le_of_lt j.toOrd.property)).1 h

theorem compare (a : occurs p x) (b : occurs p y) :
    x = y ∨ M.frame.Below J x.val y.val ∨ M.frame.Below J y.val x.val :=
  (p.good.chain J (Order.succ_le_of_lt j.toOrd.property) a b).imp_left Subtype.ext

abbrev ht (x : Carrier M j) := lev (M.frame.height x.val)

include F

theorem height (x : Carrier M j) : lv (ht x) = M.frame.height x.val :=
  lv_lev (F.facts.height _ x.property)

theorem lt_iff {x y : Carrier M j} :
    ht x < ht y ↔ M.frame.height x.val < M.frame.height y.val := by
  rw [← lv_ord,height F,height F]

theorem covers (p : Cond _ U) (z : (M.cuts ι).c.ToType) :
    ∃ q ≤ p, ∃ x : Carrier M j, occurs q x ∧ z ∈ M.node ι x.val := by
  obtain ⟨q,l,x,m,a⟩ := cover_level U F.rich ι (Order.succ_le_of_lt j.toOrd.property)
    (F.stamp z) p
  exact ⟨q,l,⟨x,shaped (p := q) m⟩,m,a⟩

theorem stamp_iff (x : Carrier M j) (i : Level) :
    embedCut (M.cuts ι).hc i ∈ M.node ι x.val ↔ i < ht x := by
  have eq : (embedCut (M.cuts ι).hc i).toOrd.val = lv i := by simp [embedCut,lv,grd,ToType.toOrd]
  have h := F.facts.initial _ x.property
  rw [h.2.2 _ (eq.trans_lt (lv_lt _)),eq,h.1,← height F x]
  exact lv_ord ..

def sequence : Sequence (Cond _ U) (Carrier M j) where
  occ := occurs
  ht := ht
  regular := F.regular
  down := occurs_down
  unique := by
    intro p x y a b e
    rcases compare a b with k|k|k
    · exact k
    · exact (((lt_iff F).mpr k.1).ne e).elim
    · exact (((lt_iff F).mpr k.1).ne e.symm).elim
  high := by
    intro p i
    obtain ⟨q,l,x,m,h⟩ := covers F p (embedCut (M.cuts ι).hc i)
    exact ⟨q,l,x,m,(stamp_iff F _ _).mp h⟩

theorem below {r s : Level} (a : (sequence F).pick r p x) (b : (sequence F).pick s p y) (lt : r < s) :
    M.frame.Below J x.val y.val := by
  have e := (lt_iff F).mp ((sequence F).inc a b lt)
  rcases compare ((sequence F).seen a) ((sequence F).seen b) with h|h|h
  · exact (e.ne (congrArg (fun x => M.frame.height x.val) h)).elim
  · exact h
  exact (e.asymm h.1).elim

omit F in
theorem gap (a : occurs p y) :
    ∃ o : Option (Set A),
      (∀ x, o = some x → x ∈ M.frame.nodes p.plan.gens J ∧ M.frame.Below J x y.val) ∧
      ∀ x ∈ M.frame.nodes p.plan.gens J, M.frame.earlier J o x → x = y.val ∨
        M.frame.Below J y.val x := by
  have chain := p.good.chain J (Order.succ_le_of_lt j.toOrd.property)
  let s := {x | x ∈ M.frame.nodes p.plan.gens J ∧ M.frame.Below J x y.val}
  by_cases e : s.Nonempty
  · have finite : s.Finite := by
      apply ((p.plan.gens.finite_toSet).image (fun g => M.frame.proj g.body J)).subset
      rintro x ⟨⟨g,m,_,rfl⟩,_⟩
      exact ⟨g,m,rfl⟩
    obtain ⟨z,hz,high⟩ := finite.exists_maximalFor M.frame.height s e
    refine ⟨some z,fun x eq => Option.some.inj eq ▸ hz,?_⟩
    intro x hx earlier
    rcases chain hx a with rfl|u|u
    · exact Or.inl rfl
    · have l : M.frame.Below J z x := earlier
      exact (l.1.not_ge (high ⟨hx,u⟩ l.1.le)).elim
    exact Or.inr u
  refine ⟨none,by simp,?_⟩
  intro x hx _
  rcases chain hx a with u|u|u
  · exact Or.inl u
  · exact (e ⟨x,hx,u⟩).elim
  exact Or.inr u

theorem decoration (a : occurs p y) (z : A) (m : z ∈ y.val) :
    ∃ q ≤ p, ∃ o : Option (Set A),
      (o,z) ∈ (q.plan.data J).dec ∧
      ∀ x, o = some x → x ∈ M.frame.nodes p.plan.gens J ∧ M.frame.Below J x y.val := by
  obtain ⟨o,mem,h⟩ := gap a
  let old := p.plan.data J
  let e : Entry A (Coding.Labels τ) :=
    {old with dec := insert (o,z) old.dec,finiteDec := old.finiteDec.insert _}
  have ha : J ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  suffices ∃ q ≤ p, q.plan.data J = e ∧ q.plan.gens = p.plan.gens by
    obtain ⟨q,k,b,_⟩ := this
    exact ⟨q,k,o,by rw [b]; exact mem_insert _ _,mem⟩
  refine changeEntry p ha e ⟨?_,(p.good.typed J).2⟩
    ⟨subset_insert _ _,Subset.rfl⟩ ?_
  · intro x v u
    rcases mem_insert_iff.mp u with eq|u
    · have := F.facts.level _ y.property m
      rwa [(Prod.mk.inj eq).2]
    exact (p.good.typed J).1 x v u
  intro w hw
  obtain ⟨d,k⟩ := p.good.valid J ha w hw
  refine ⟨⟨d,k.chain,e.finiteDec,k.finite_tests,?_,?_,k.tested,k.passes⟩,le_rfl⟩
  · intro x v u
    rcases mem_insert_iff.mp u with eq|u
    · exact (mem _ (Prod.mk.inj eq).1.symm).1
    exact k.anchored u
  · intro x v u g hg above
    rcases mem_insert_iff.mp u with eq|u
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases h _ hg above with rfl|lt
      · exact m
      exact lt.2.2.1 m
    exact k.decor u hg above

theorem continuity {δ : Level} (lim : Reading.Limit δ) (sel : (sequence F).pick δ p y)
    (z : (M.cuts ι).c.ToType) (mem : z ∈ M.node ι y.val) :
    ∃ q ≤ p, ∃ i < δ, ∃ x, (sequence F).pick i q x ∧ z ∈ M.node ι x.val := by
  let C := sequence F
  obtain ⟨q,k,o,d,f⟩ := decoration F (C.seen sel) (M.frame.obj z.toOrd.val) mem
  have step : ∃ r ≤ q, ∃ i < δ, ∃ x, C.pick i r x ∧ M.frame.earlier J o x.val := by
    cases o with
    | none =>
      obtain ⟨i,hi⟩ := lim.1
      obtain ⟨r,l,x,a⟩ := C.total i q
      exact ⟨r,l,i,hi,x,a,trivial⟩
    | some b =>
      obtain ⟨m,lt⟩ := f _ rfl
      let u : Carrier M j := ⟨b,shaped (p := p) m⟩
      have bq : occurs q u := occurs_down k m
      obtain ⟨r,l,i,a⟩ := C.indexed bq
      have id := C.lt a (C.lower (l.trans k) sel) ((lt_iff F).mpr lt.1)
      obtain ⟨j,ij,jd⟩ := lim.2 i id
      obtain ⟨s,h,x,w⟩ := C.total j r
      exact ⟨s,h.trans l,j,jd,x,w,below F (C.lower h a) w ij⟩
  obtain ⟨r,l,i,id,x,w,v⟩ := step
  have ha : J ≤ θ.ord := Order.succ_le_of_lt j.toOrd.property
  have e := (l J ha).2.1.1 d
  have valid := (r.good.valid J ha {r.plan} (M.base.sat_self _ _)).2
  exact ⟨r,l.trans k,i,id,x,w,valid.decor e (C.seen w) v⟩

end Arrange

end
end Moore.PsiBool
