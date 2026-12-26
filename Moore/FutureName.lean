import Moore.Future
import Moore.HullCardinals
import Moore.LiftClosure

/-!
From the future-antichain bound to preservation of products on the
unused lists. Relations used for individual names can be partial.
A maximal family of decisions is built in the ground universe. In a
prefix interpretation only the stored relations and their dense sets
are used. The existence of a name for each antichain is explicit.
-/
namespace Moore.Iteration.Future
open Traces Set
open Mixed.Block (Bundle)
open Continuum (CCC)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i : O} {U : Type} [Preorder U]

/-- Pairs of raw conditions and nodes positively decided as members. -/
abbrev Relation (A : Type u) (L : Type v) (U : Type) := Set (Plan A L × U)

structure Sound (F : Language A L W B) (i : O) (R : Relation A L U) : Prop where
  good : ∀ p x, (p,x) ∈ R → Good F i p
  anti : ∀ p x, (p,x) ∈ R → ∀ q y, (q,y) ∈ R →
    Compatible F i p q → Continuum.Compatible x y → x = y

theorem extend {R : Relation A L U} (h : Sound F i R) :
    ∃ M : Relation A L U, R ⊆ M ∧ Maximal (Sound F i) M := by
  apply zorn_subset_nonempty {M | Sound F i M} _ R h
  intro c sub chain _
  refine ⟨⋃₀ c,?_,fun _ m => subset_sUnion_of_mem m⟩
  constructor
  · intro p x m
    obtain ⟨D,hd,hp⟩ := mem_sUnion.mp m
    exact (show Sound F i D from sub hd).good p x hp
  · intro p x m q y n
    obtain ⟨C,hc,hp⟩ := mem_sUnion.mp m
    obtain ⟨D,hd,hq⟩ := mem_sUnion.mp n
    obtain ⟨E,he,s,t⟩ := chain.directedOn C hc D hd
    exact (show Sound F i E from sub he).anti p x (s hp) q y (t hq)

theorem complete {M : Relation A L U} (max : Maximal (Sound F i) M)
    {p : Plan A L} (hp : Good F i p) (s : U) :
    ∃ q x, (q,x) ∈ M ∧ Compatible F i p q ∧ Continuum.Compatible s x := by
  by_contra bad
  have ins : Sound F i (insert (p,s) M) := by
    constructor
    · rintro q x (e|m)
      · obtain rfl := (Prod.mk.inj e).1
        exact hp
      · exact max.1.good q x m
    intro a x m b y n le c
    rcases m with e|m <;> rcases n with f|n
    · exact (Prod.mk.inj e).2.trans (Prod.mk.inj f).2.symm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (bad ⟨b,y,n,le,c⟩).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      obtain ⟨r,hr,u,v⟩ := le
      obtain ⟨t,l,k⟩ := c
      exact (bad ⟨a,x,m,⟨r,hr,v,u⟩,t,k,l⟩).elim
    · exact max.1.anti a x m b y n le c
  have hit : (p,s) ∈ M := max.2 ins (subset_insert _ _) (mem_insert _ _)
  exact bad ⟨p,s,hit,⟨p,hp,through_self F _ _,through_self F _ _⟩,s,le_rfl,le_rfl⟩

def asName (hF : Persistent F) {M : Relation A L U} (max : Maximal (Sound F i) M) :
    AntichainName F i U where
  decides q x := ∃ p, (p,x) ∈ M ∧ Through F i q p
  antichain := by
    rintro p q x y ⟨r,hr,rp,rq⟩ ⟨a,ma,pa⟩ ⟨b,mb,qb⟩
    exact max.1.anti a x ma b y mb
      ⟨r,hr,through_trans F hF rp pa,through_trans F hF rq qb⟩
  maximal := by
    intro p hp s
    obtain ⟨q,x,hx,⟨r,hr,rp,rq⟩,c⟩ := complete max hp s
    exact ⟨r,hr,rp,x,⟨q,hx,rq⟩,c⟩

def possible (F : Language A L W B) (i : O) (R : Relation A L U) (q : Plan A L) :=
  {x | ∃ p, (p,x) ∈ R ∧ Compatible F i q p}

def counted (F : Language A L W B) (i : O) (R : Relation A L U) :=
  {q | (possible F i R q).Countable}

/-- Ground preservation statement for one product. -/
def Bounded (F : Language A L W B) (i : O) (U : Type) [Preorder U] :=
  ∀ R : Relation A L U, Sound F i R → DenseOne F i (counted F i R)

theorem bounded {G : Skolem.Geometry F} {D : AntichainChoice U}
    {E : Type*} {g : Skolem.Rule E} {code : Skolem.Tag A L U ↪ E}
    (step : Skolem.AmbientStep G D i g code)
    (hF : Persistent F) (cc : CCC U) : Bounded F i U := by
  intro R sound p hp
  obtain ⟨M,sub,max⟩ := extend sound
  obtain ⟨q,hq,qp,small⟩ := step.future hF cc (asName hF max) hp
  refine ⟨q,hq,qp,small.mono ?_⟩
  rintro x ⟨a,m,r,hr,rq,ra⟩
  exact ⟨r,hr,rq,a,sub m,ra⟩

variable {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O} {w : W} {ground : Set (Set (Plan A L))}

/-- An old relation suffices if it covers the given antichain on the
current prefix filter and its particular dense set was retained. -/
def Covered (F : Language A L W B) (i : O) (w : W)
    (ground : Set (Set (Plan A L))) (old : Set (Relation A L U)) :=
  ∀ a : Set U, a.Pairwise Continuum.Incompatible →
    ∃ R ∈ old, Sound F i R ∧ counted F i R ∈ ground ∧
      ∀ x ∈ a, ∃ p, Member F i w p ∧ (p,x) ∈ R

theorem ccc_of_old {old : Set (Relation A L U)} (filter : PrefixFilter F i w)
    (gen : Meets F i w ground) (names : Covered F i w ground old)
    (saved : ∀ R ∈ old, Sound F i R → DenseOne F i (counted F i R)) : CCC U := by
  intro a ha
  obtain ⟨R,m,ok,oldE,hit⟩ := names a ha
  obtain ⟨q,hq,small⟩ := gen _ oldE (saved R m ok)
  apply (show (possible F i R q).Countable from small).mono
  intro x hx
  obtain ⟨p,hp,d⟩ := hit x hx
  obtain ⟨r,hr,rq,rp⟩ := filter.directed q p hq hp
  exact ⟨p,d,r,hr.1,rq,rp⟩

def Keeps (C : Mixed.Block.Table T Idx S) (time : S → O) (F : Language A L W B) (i : O) :=
  ∀ U : Bundle S Idx, U.Unused time i → Bounded F i (C.product U)

/-- For each unused product take the recorded relations for that product. -/
abbrev Records (C : Mixed.Block.Table T Idx S) (A : Type u) (L : Type v) :=
  ∀ U : Bundle S Idx, Set (Relation A L (C.product U))

def Named (C : Mixed.Block.Table T Idx S) (time : S → O) (F : Language A L W B) (i : O)
    (w : W) (ground : Set (Set (Plan A L))) (old : Records C A L) :=
  ∀ U : Bundle S Idx, U.Unused time i → Covered F i w ground (old U)

def Stored (C : Mixed.Block.Table T Idx S) (time : S → O) (F : Language A L W B) (i : O)
    (old : Records C A L) :=
  ∀ U : Bundle S Idx, U.Unused time i → ∀ R ∈ old U, Sound F i R →
    DenseOne F i (counted F i R)

theorem Keeps.store (keep : Keeps C time F i) (old : Records C A L) :
    Stored C time F i old := fun U hu R _ ok => keep U hu R ok

theorem independent {old : Records C A L} (filter : PrefixFilter F i w)
    (gen : Meets F i w ground) (names : Named C time F i w ground old)
    (saved : Stored C time F i old) : C.Independent time i :=
  fun U hu => ccc_of_old filter gen (names U hu) (saved U hu)

end
end Moore.Iteration.Future
