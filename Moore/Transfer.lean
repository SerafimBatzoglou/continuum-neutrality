import Moore.StageBridge
import Moore.Regions

/-!
# The product master transfer at successors

A prefix master guarantees that the values of the ground-object names
from the elementary set are internal. In the prefix extension the local
stage master theorem is applied to the projected dense family. The lifting
theorem then returns a compatible ground representative.
-/

namespace Moore.Iteration
open Moore.Traces Set Ordinal Reading Successor
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z J Y U : Type} [PartialOrder X] [OrderBot X]
  [Preorder Y] [Preorder U] {a b c : O} {hc : ω₁ < c} {K : Key}
  {F : Language A L W B} {i : O} {w : W} {P : Stage X Z J a b hc K}

variable {M : Set A} {N : Elementary F M U} {D : DenseFamily A L U}

/-- The properties of a name for a ground pair used in the ground
intersection argument. A name with a partial value may be completed
by giving it a fixed ground default. -/
structure PairName (N : Elementary F M U) (i : O) where
  decides : Plan A L → Plan A L → U → Prop
  dense : ∀ p, Good F i p → ∃ q, Good F i q ∧ Through F i q p ∧ ∃ r t, decides q r t
  unique : ∀ p q r t r' t', Compatible F i p q → decides p r t → decides q r' t' →
    r = r' ∧ t = t'
  inModel : N.knowsD (fun p _ => ∃ r t, decides p r t)
  reflect : ∀ p, N.knows p → (∃ r t, decides p r t) →
    ∃ r t, N.knows r ∧ N.knowsU t ∧ decides p r t

def Lifted (N : Elementary F M U) (i : O) (w : W) (r : Plan A L) (t : U) : Prop :=
  ∃ T : PairName N i, ∃ p, Member F i w p ∧ T.decides p r t

theorem ground_intersection (hF : Persistent F) (G : PrefixFilter F i w)
    (ih : Master F N i) {p : Plan A L} (hp : Member F i w p) (mp : Contains F M i p)
    {r : Plan A L} {t : U} (h : Lifted N i w r t) : N.knows r ∧ N.knowsU t := by
  obtain ⟨T,v,hv,dv⟩ := h
  obtain ⟨u,hu,hup,huv⟩ := G.directed _ _ hp hv
  have dense : Dense F i (fun q _ => ∃ a b, T.decides q a b) (U := U) := by
    intro z hz s
    obtain ⟨q,hq,hqz,eq⟩ := T.dense z hz
    exact ⟨q,s,hq,hqz,le_rfl,eq⟩
  obtain ⟨q,_,nq,_,_,eq,⟨z,hz,hzu,hzq⟩,_⟩ :=
    ih u hu.1 (contains_mono F hup mp) _ T.inModel dense t
  obtain ⟨a,b,na,nb,dq⟩ := T.reflect _ nq eq
  obtain ⟨rfl,rfl⟩ := T.unique _ _ _ _ _ _ ⟨z,hz,through_trans F hF hzu huv,hzq⟩ dv dq
  exact ⟨na,nb⟩

namespace View

variable (V : View F i w P Y)

/-- Projected pairs with their ground representatives. -/
def Representative (D : DenseFamily A L U) (v : Stage.Step X Z J) (s : Y × U)
    (r : Plan A L) : Prop :=
  InQuotient F i w r ∧ V.code v s.1 = last F i r ∧ D r s.2

def projected (D : DenseFamily A L U) (v : Stage.Step X Z J) (s : Y × U) : Prop :=
  ∃ r, V.Representative D v s r

theorem dense_pairs (hF : Persistent F) (G : PrefixFilter F i w)
    {ground : Set (Set (Plan A L))} (gen : Meets F i w ground)
    (definable : GroundBelow F i ground D) (hd : Dense F (Order.succ i) D) :
    DensePairs P.frame (V.projected D) := by
  intro v hv s
  obtain ⟨r,t,hr,he,ht,hdr⟩ :=
    quotient_dense F hF G gen definable hd (V.code_valid hv s.1) s.2
  obtain ⟨e,b,hv',ext,le,code⟩ := V.represents_ext (local_last F hF hr) he hv
  exact ⟨e,(b,t),hv',ext,⟨le,ht⟩,r,hr,code,hdr⟩

theorem master_entry {q : Plan A L} {d : Stage.Step X Z J} {y : Y}
    (mi : F.obj i ∈ M) (mq : Contains F M (Order.succ i) q)
    (hd : Successor.Valid P.frame d) (eq : V.code d y = last F i q) :
    ∃ m, V.node m = F.proj M (Order.succ i) ∧ Successor.Master P.frame d m := by
  have h : F.proj M (Order.succ i) ∈ (V.code d y).nodes := by
    rw [eq]; exact mq _ le_rfl (F.active_succ mi)
  obtain ⟨m,hm,nm,em⟩ := h
  exact ⟨m,em,hd,hm,nm⟩


/-- Elementary closure in the prefix extension. The selector is selected
inside the lifted model, from the existence statement supplied by ccc.
The reflection clause returns a name from the elementary set, not its
ground membership, which is obtained by `ground_intersection`. -/
structure Audience (N : Elementary F M U) (D : DenseFamily A L U) where
  cuts : Game.Cuts a b c
  accept : Stage.Step X Z J → Y × U → Prop
  known : Selector P.frame (V.projected D) → Prop
  select : Nonempty (Selector P.frame (V.projected D)) →
    ∃ T : Selector P.frame (V.projected D), known T
  closed : ∀ T, known T → ∀ m, m ≠ ⊥ → V.node m = F.proj M (Order.succ i) →
    P.ClosedModel cuts T m accept
  ladders : ∀ m, m ≠ ⊥ → V.node m = F.proj M (Order.succ i) →
    Game.Cuts.Ladders a b (P.node m) P.label
  reflect : ∀ d y, accept d y → V.projected D d y →
    ∃ r, Lifted N i w r y.2 ∧ V.Representative D d y r

/-- Apply the selector-closed region theorem to the projected family.
After finding a local common extension, we lift its block and chain
simultaneously. The internal ground pair comes from prefix predensity. -/
theorem transfer (hF : Persistent F) (G : PrefixFilter F i w)
    {ground : Set (Set (Plan A L))} (gen : Meets F i w ground)
    (definable : GroundBelow F i ground D) (hd : Dense F (Order.succ i) D)
    (ih : Master F N i) (mi : F.obj i ∈ M)
    (cc : Continuum.CCC (Y × U)) (R : V.Audience N D)
    {q : Plan A L} (hq : InQuotient F i w q) (mq : Contains F M (Order.succ i) q)
    (s : U) :
    ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F (Order.succ i) r ∧ D r t ∧
      Compatible F (Order.succ i) q r ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  obtain ⟨p,hp,hpq,_⟩ := in_prefix F hF hq
  have mp : Contains F M i p :=
    contains_mono F hpq (fun k hk => mq k (hk.trans (Order.lt_succ i).le))
  obtain ⟨d,y,hd',eq⟩ := V.represents (local_last F hF hq)
  obtain ⟨m,em,hm⟩ := V.master_entry mi mq hd' eq
  obtain ⟨T,nt⟩ := R.select (selector_exists P.frame (V.projected D) cc)
  have closed := R.closed T nt m hm.actual em
  obtain ⟨v,u,hu,acc,⟨z,hz,hzu⟩,f,hf,hfd,hfv⟩ :=
    closed.master hm (R.ladders m hm.actual em) (V.dense_pairs hF G gen definable hd) (y,s)
  obtain ⟨r,lr,hr,er,dr⟩ := R.reflect v u acc hu
  obtain ⟨nr,nt⟩ := ground_intersection hF G ih hp mp lr
  have eq' : Ext F i w (V.code f z.1) (last F i q) := by
    rw [← eq]; exact V.code_ext hfd hz.1
  have er' : Ext F i w (V.code f z.1) (last F i r) := by
    rw [← er]; exact V.code_ext hfv hzu.1
  obtain ⟨k,hk,hkq,hkr⟩ := lift_compat F hF G hq hr (V.code_valid hf z.1) eq' er'
  exact ⟨r,u.2,nr,nt,hr.1,dr,⟨k,hk.1,hkq,hkr⟩,z.2,hz.2,hzu.2⟩

end View

/-- Background data in a prefix extension. Types of conditions and labels
can vary with the prefix. Labels need not have the same interpretation
in different worlds. -/
structure WorldData (N : Elementary F M U) (i : O) (w : W) (D : DenseFamily A L U) where
  filter : PrefixFilter F i w
  ground : Set (Set (Plan A L))
  generic : Meets F i w ground
  below : GroundBelow F i ground D
  X : Type
  Z : Type
  J : Type
  Y : Type
  [orderX : PartialOrder X]
  [botX : OrderBot X]
  [orderY : Preorder Y]
  a : O
  b : O
  c : O
  hc : ω₁ < c
  K : Key
  stage : Stage X Z J a b hc K
  view : View F i w stage Y
  cc : Continuum.CCC (Y × U)
  audience : view.Audience N D

/-- External forcing and elementary-structure hypotheses for a single
successor step. They need only be supplied over a prefix condition
containing the trace and for a ground family in the model. -/
def Background (N : Elementary F M U) (i : O) : Prop :=
  ∀ p, Good F i p → Contains F M i p →
    ∀ D, N.knowsD D → Dense F (Order.succ i) D →
      ∃ w, Member F i w p ∧ Nonempty (WorldData N i w D)

theorem successor_master (hF : Persistent F)
    (mi : F.obj i ∈ M) (ih : Master F N i) (bg : Background N i) :
    Master F N (Order.succ i) := by
  intro q hq mq D nd hd s
  obtain ⟨p,hp,hpq,_⟩ := restrict F hF (Order.lt_succ i).le hq
  have mp : Contains F M i p :=
    contains_mono F hpq (fun k hk => mq k (hk.trans (Order.lt_succ i).le))
  obtain ⟨w,mem,⟨R⟩⟩ := bg p hp mp D nd hd
  let _ := R.orderX
  let _ := R.botX
  let _ := R.orderY
  exact R.view.transfer hF R.filter R.generic R.below hd ih mi R.cc R.audience
    ⟨hq,admits_succ F hF hpq mem.2⟩ mq s

/-- Master condition induction with the successor and limit combinatorics
discharged. In particular no hypothesis of product predensity occurs in
the background. -/
theorem full_master (hF : Persistent F) {α : O}
    (N : Elementary F M U) (C : AntichainChoice U)
    (closure : ClosedAtZero F N C) (cc : Continuum.CCC U)
    (zero : F.obj 0 ∈ M) (succ : ∀ i < α, F.obj i ∈ M → F.obj (Order.succ i) ∈ M)
    (pred : ∀ i < α, F.obj (Order.succ i) ∈ M → F.obj i ∈ M)
    (bg : ∀ i < α, F.obj i ∈ M → Background N i)
    (ha : F.obj α ∈ M) : Master F N α :=
  iterate_master F hF N C closure cc zero succ pred
    (fun i hi mi ih => successor_master hF mi ih (bg i hi mi)) α le_rfl ha

end
end Moore.Iteration



