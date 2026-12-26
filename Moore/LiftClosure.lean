import Moore.Transfer

/-!
# Elementary closure for the successor interface

This supplies the selector and game closure in the transfer argument
from elementary-set operations on the small sorts. The operator
`regionOp` and the selector are fixed in that set. The model is closed
under applying its functions, forming finite sets and unpacking
countable sets. We also prove that the strict predecessors of an
available node are countable.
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

/-- Membership on small sets of the prefix world. -/
structure Hull where
  mem : {T : Type} → T → Prop
  app : ∀ {T S : Type} {f : T → S} {x}, mem f → mem x → mem (f x)
  pair : ∀ {T S : Type} {x : T} {y : S}, mem (x,y) → mem x ∧ mem y
  finite : ∀ {T : Type} {s : Finset T}, mem s ↔ ∀ x ∈ s, mem x
  count : ∀ {T : Type} {s : Set T}, mem s → s.Countable → ∀ x ∈ s, mem x

namespace View
variable (V : View F i w P Y)

theorem node_count {x : X} (nx : x ≠ ⊥) : (V.node x).Countable :=
  (V.available x nx).1.1

include V in
theorem body_count {x : X} (nx : x ≠ ⊥) : (P.body x).Countable := by
  refine ((V.node_count nx).preimage V.item.injective).mono ?_
  exact fun d h => (V.contains d x nx).mpr h

/-- Codes must separate available nodes. -/
def Distinct : Prop :=
  ∀ x y, x ≠ ⊥ → y ≠ ⊥ → F.name (V.node x) = F.name (V.node y) → x = y

theorem pred_count (distinct : V.Distinct) (x : X) : (Iio x).Countable := by
  by_cases nx : x = ⊥
  · simp [nx]
  let low := {y | y ≠ ⊥ ∧ y < x}
  have maps : MapsTo (fun y => F.name (V.node y)) low (V.node x) :=
    fun y h => ((V.below y x h.1 nx).mp h.2).2.1
  have cnt := maps.countable_of_injOn (fun y hy z hz => distinct _ _ hy.1 hz.1)
    (V.node_count nx)
  apply ((countable_singleton (⊥ : X)).union cnt).mono
  intro y hy
  by_cases h : y = ⊥
  · exact Or.inl h
  · exact Or.inr ⟨h,hy⟩

/-- The membership identifications and operations needed in the
elementary set of the prefix world. `ordinals` records the coding
of the ordinal inclusion into the ambient level. -/
structure Membership (N : Elementary F M U) (D : DenseFamily A L U) where
  H : Hull
  names : V.Distinct
  bot : (P.body ⊥) = ∅
  nodes : ∀ x, x ≠ ⊥ → (H.mem x ↔ F.name (V.node x) ∈ M)
  bottom : H.mem (⊥ : X)
  decorations : ∀ d, H.mem d ↔ V.item d ∈ M
  ordinals : ∀ d, H.mem d ↔ H.mem (P.stamp d)
  cuts : Game.Cuts a b c
  ladders : ∀ x, x ≠ ⊥ → Game.Cuts.Ladders a b (P.node x) P.label
  makeBare : ∀ r : Stage.Step X Z J, H.mem r.nodes → (∀ x, r.tests x = ∅) →
    (∀ x ∉ r.nodes, r.dec x = ∅) → (∀ x ∈ r.nodes, H.mem (r.dec x)) → H.mem r
  support : H.mem (fun r : Stage.Step X Z J => r.nodes)
  decor : H.mem (fun r : Stage.Step X Z J => r.dec)
  select : Nonempty (Selector P.frame (V.projected D)) →
    ∃ T : Selector P.frame (V.projected D), H.mem T
  picks : ∀ T : Selector P.frame (V.projected D), H.mem T → H.mem T.pick
  op : ∀ T : Selector P.frame (V.projected D), H.mem T →
    H.mem (Stage.regionOp cuts P T)
  reflects : ∀ d y, H.mem (d,y) → V.projected D d y →
    ∃ r, Lifted N i w r y.2 ∧ V.Representative D d y r

namespace Membership
variable {V} (R : V.Membership N D) {m : X}

theorem node_iff (nm : m ≠ ⊥) (em : V.node m = F.proj M (Order.succ i)) (x : X) :
    R.H.mem x ↔ x < m := by
  by_cases nx : x = ⊥
  · rw [nx]; exact iff_of_true R.bottom (bot_lt_iff_ne_bot.mpr nm)
  rw [R.nodes _ nx,V.below _ _ nx nm,em]
  refine ⟨?_,fun h => h.2.1.1⟩
  intro h
  have hx := (V.available _ nx).1
  have pa : F.proj (V.node x) (Order.succ i) = V.node x :=
    inter_eq_self_of_subset_left hx.2.2.2.1
  have lt := F.internal_proj_below N.model hx.1 h hx.2.2.1.2
  rwa [pa] at lt

theorem dec_iff (nm : m ≠ ⊥) (em : V.node m = F.proj M (Order.succ i)) (d : Z) :
    R.H.mem d ↔ d ∈ P.body m := by
  rw [R.decorations,← V.contains _ _ nm,em]
  exact ⟨fun h => ⟨h,V.level _⟩,fun h => h.1⟩

theorem point_iff (nm : m ≠ ⊥) (em : V.node m = F.proj M (Order.succ i)) (d : c.ToType) :
    R.H.mem d ↔ d ∈ P.node m := by
  rw [R.ordinals,R.dec_iff nm em, P.proj]


theorem closed (nm : m ≠ ⊥) (em : V.node m = F.proj M (Order.succ i))
    (T : Selector P.frame (V.projected D)) (known : R.H.mem T) :
    P.ClosedModel R.cuts T m (fun d y => R.H.mem (d,y)) := by
  have lower (S : Finset X) (h : ∀ x ∈ S, x < m) : R.H.mem S :=
    R.H.finite.mpr (fun x hx => (R.node_iff nm em x).mpr (h x hx))
  have inside (s : Finset Z) (h : ↑s ⊆ P.body m) : R.H.mem s :=
    R.H.finite.mpr (fun d hd => (R.dec_iff nm em d).mpr (h hd))
  refine ⟨?_,?_,fun x _ => V.pred_count R.names x,?_,?_⟩
  · have eq : P.node ⊥ = ∅ := by
      ext d
      rw [P.proj,R.bot]
      exact Iff.rfl
    exact eq ▸ countable_empty
  · intro x _
    by_cases h : x = ⊥
    · rw [h,R.bot]; exact countable_empty
    exact V.body_count h
  · intro S hs B hb t ht u hu
    have mem := R.H.app (R.H.app (R.op T known) (lower S hs)) (inside B hb)
    have mt : R.H.mem t :=
      R.H.finite.mpr (fun x hx => (R.point_iff nm em x).mpr (ht hx))
    apply (R.point_iff nm em u).mp
    exact R.H.count (R.H.app mem mt) (Stage.regionOp_count R.cuts t) u hu
  · intro S hs r hr l hl f hf d y hdy
    have mr : R.H.mem r := by
      refine R.makeBare r ?_ hr.tests ?_ ?_
      · rw [hr.nodes]; exact lower S hs
      · rw [hr.nodes]; exact hr.outside
      · rw [hr.nodes]; exact fun x hx => inside _ (hr.decor x hx)
    have ml := (R.node_iff nm em l).mpr (hs _ hl)
    have mf := lower f (fun x hx => lt_trans (hf hx) (hs _ hl))
    have mp := R.H.app (R.H.app (R.H.app (R.picks T known) mr) ml) mf
    have mem := R.H.count mp (T.count r l f) (d,y) hdy
    have md := (R.H.pair mem).1
    have mx : ∀ x ∈ d.nodes, R.H.mem x := R.H.finite.mp (R.H.app R.support md)
    refine ⟨fun x hx => (R.node_iff nm em x).mp (mx x hx),?_,mem⟩
    intro x hx z hz
    have mz := R.H.finite.mp (R.H.app (R.H.app R.decor md) (mx x hx)) z hz
    exact (R.dec_iff nm em z).mp mz

def audience : V.Audience N D where
  cuts := R.cuts
  accept := fun d y => R.H.mem (d,y)
  known := R.H.mem
  select := R.select
  closed := fun T h _ nm em => R.closed nm em T h
  ladders := fun m nm _ => R.ladders m nm
  reflect := R.reflects

end Membership
end View

/-- A presentation of the successor in the prefix extension. `Membership`
uses function evaluation, countable unfolding and fixed parameters, with
neither a master assertion nor an amalgamation requirement. -/
def Presented (N : Elementary F M U) (i : O) (w : W) (D : DenseFamily A L U) : Prop :=
  ∃ (X Z J Y : Type) (_ : PartialOrder X) (_ : OrderBot X) (_ : Preorder Y)
    (a b c : O) (hc : ω₁ < c) (K : Key) (P : Stage X Z J a b hc K)
    (V : View F i w P Y), Continuum.CCC (Y × U) ∧ Nonempty (V.Membership N D)

def ForcingData (N : Elementary F M U) (i : O) : Prop :=
  ∀ p, Good F i p → Contains F M i p → ∀ D, N.knowsD D → Dense F (Order.succ i) D →
    ∃ w, Member F i w p ∧ PrefixFilter F i w ∧
      (∃ ground, Meets F i w ground ∧ GroundBelow F i ground D) ∧ Presented N i w D

theorem background_of_data (data : ForcingData N i) : Background N i := by
  intro p hp mp D nd hd
  obtain ⟨w,mem,G,⟨ground,gen,below⟩,
    X,Z,J,Y,ox,bx,oy,a,b,c,hc,K,P,V,cc,⟨R⟩⟩ := data p hp mp D nd hd
  exact ⟨w,mem,⟨⟨G,ground,gen,below,X,Z,J,Y,a,b,c,hc,K,P,V,cc,R.audience⟩⟩⟩

theorem master_under_closure (hF : Persistent F) {α : O}
    (N : Elementary F M U) (C : AntichainChoice U)
    (closure : ClosedAtZero F N C) (cc : Continuum.CCC U)
    (zero : F.obj 0 ∈ M) (succ : ∀ i < α, F.obj i ∈ M → F.obj (Order.succ i) ∈ M)
    (pred : ∀ i < α, F.obj (Order.succ i) ∈ M → F.obj i ∈ M)
    (ext : ∀ i < α, F.obj i ∈ M → ForcingData N i)
    (ha : F.obj α ∈ M) : Master F N α :=
  full_master hF N C closure cc zero succ pred
    (fun i hi mi => background_of_data (ext i hi mi)) ha

end
end Moore.Iteration




