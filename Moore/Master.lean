import Moore.Limit
import Moore.BlockCC
import Continuum.NiceNames

/-!
# Master induction and the product preservation argument

We isolate the successor induction hypothesis. The base case uses ccc
of the ground poset. The limit step needs no successor information
other than product predensity at earlier cuts belonging to the model.
-/

namespace Moore.Iteration
open Moore.Traces Moore.Traces.Frame Set

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
variable (F : Language A L W B)

theorem empty_good (α : O) : Good F α (bare ∅) := by
  apply good_bare F (by simp)
  rintro _ _ _ ⟨_,h,_⟩
  exact False.elim (Finset.notMem_empty _ h)

theorem unique_zero {q : Plan A L} (hq : Good F 0 q) : q = bare ∅ := by
  have hg : q.gens = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro g h
    obtain ⟨_,hle,ha,_⟩ := hq.gen g h
    exact ha.2.1.not_ge hle
  have hd : q.data = fun _ => blank := by
    funext k
    rcases eq_or_lt_of_le (show 0 ≤ k from zero_le) with h|h
    · rw [← h]; exact (zero_blank F hq).2
    exact (above_empty F hq h).2
  cases q
  simp only at hg hd
  simp [bare,hg,hd]

/-- One may choose this function once in the ambient structure, before
choosing the elementary set. -/
structure AntichainChoice (U : Type) [Preorder U] where
  pick : Set U → Set U
  sub : ∀ s, pick s ⊆ s
  anti : ∀ s, (pick s).Pairwise Continuum.Incompatible
  maximal : ∀ s, ∀ p ∈ s, ∃ q ∈ pick s, Continuum.Compatible p q

theorem choose_antichains (U : Type) [Preorder U] : Nonempty (AntichainChoice U) := by
  choose t sub anti max using fun s : Set U => Continuum.antichain s
  exact ⟨⟨t,sub,anti,max⟩⟩

/-- Definable closure under the chosen antichain operation and
countable unfolding, only for the projections needed at zero. -/
def ClosedAtZero {M : Set A} (N : Elementary F M U) (C : AntichainChoice U) : Prop :=
  ∀ D, N.knowsD D → let s := {t | D (bare ∅) t}
    (C.pick s).Countable → ∀ t ∈ C.pick s, N.knowsU t

theorem base_master {M : Set A} (N : Elementary F M U)
    (C : AntichainChoice U) (closure : ClosedAtZero F N C) (cc : Continuum.CCC U) :
    Master F N 0 := by
  intro q hq _ D nd hd s
  obtain rfl := unique_zero F hq
  obtain ⟨r,t,hr,_,ht,dr⟩ := hd _ hq s
  obtain rfl := unique_zero F hr
  let Z := {t | D (bare ∅) t}
  obtain ⟨u,hu,z,zt,zu⟩ := C.maximal Z t dr
  have ku := closure D nd (cc _ (C.anti Z)) u hu
  exact ⟨_,u,N.pack ∅ (by simp [Frame.Internal]),ku,hq,C.sub Z hu,
    ⟨_,hq,through_self F _ _,through_self F _ _⟩,z,zt.trans ht,zu⟩

/-- Induction from the successor transfer alone. The model and the
future product are fixed through this induction. -/
theorem iterate_master (hF : Persistent F) {α : O} {M : Set A}
    (N : Elementary F M U) (C : AntichainChoice U)
    (closure : ClosedAtZero F N C) (cc : Continuum.CCC U)
    (zero : F.obj 0 ∈ M) (succ : ∀ i < α, F.obj i ∈ M → F.obj (Order.succ i) ∈ M)
    (pred : ∀ i < α, F.obj (Order.succ i) ∈ M → F.obj i ∈ M)
    (step : ∀ i < α, F.obj i ∈ M → Master F N i → Master F N (Order.succ i)) :
    ∀ β ≤ α, F.obj β ∈ M → Master F N β := by
  intro β hb mb
  induction β using Ordinal.limitRecOn with
  | zero => exact base_master F N C closure cc
  | add_one i ih =>
    have hi := (Order.lt_succ i).trans_le hb
    have mi := pred i hi mb
    exact step i hi mi (ih hi.le mi)
  | limit β lim ih =>
    exact limit_master F hF N lim.bot_lt (fun _ h => lim.succ_lt h) zero
      (fun i h => succ i (h.trans_le hb)) mb (fun i h => ih i h (h.le.trans hb))

/-- Every internal condition extends to a product master. -/
theorem proper_at (hF : Persistent F) {α : O} {M : Set A}
    (N : Elementary F M U) (m : Master F N α) (cnt : M.Countable)
    (shapeM : ∀ k ≤ α, F.active M k → F.shape k (F.proj M k))
    {p : Plan A L} (hp : Good F α p) (np : N.knows p) :
    ∃ q, Good F α q ∧ Through F α q p ∧
      ∀ u, Good F α u → Through F α u q → ∀ D, N.knowsD D → Dense F α D →
        ∀ s : U, ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F α r ∧ D r t ∧
          Compatible F α u r ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  obtain ⟨q,hq,hqp,mq,_⟩ := add_master F hF N.model cnt shapeM hp (N.unpack _ p hp np)
  exact ⟨q,hq,hqp,fun u hu huq => m u hu (contains_mono F huq mq)⟩


/-- The two forcing-theoretic properties of a maximal-antichain name
used here. `decides p x` means p forces x to be a member. The second
clause asks to decide some member compatible with a given ground entry,
after strengthening an arbitrary condition. -/
structure AntichainName (α : O) (U : Type) [Preorder U] where
  decides : Plan A L → U → Prop
  antichain : ∀ p q x y, Compatible F α p q → decides p x → decides q y →
    Continuum.Compatible x y → x = y
  maximal : ∀ p, Good F α p → ∀ s, ∃ q, Good F α q ∧ Through F α q p ∧
    ∃ x, decides q x ∧ Continuum.Compatible s x

variable {α : O}
def Decisions (T : AntichainName F α U) : DenseFamily A L U :=
  fun r t => ∃ x, T.decides r x ∧ t ≤ x

theorem decisions_dense (T : AntichainName F α U) : Dense F α (Decisions F T) := by
  intro p hp s
  obtain ⟨q,hq,hqp,x,hx,t,ts,tx⟩ := T.maximal p hp s
  exact ⟨q,t,hq,hqp,ts,x,hx,tx⟩

/-- Product predensity bounds all possible decisions below the master
by one countable ground set. The two closure assumptions are definable
closure and reflection for the decision relation with T as parameter. -/
theorem preserves_ccc {M : Set A} (N : Elementary F M U) (m : Master F N α)
    (count : {t | N.knowsU t}.Countable)
    (T : AntichainName F α U) (nd : N.knowsD (Decisions F T))
    (choose : ∀ r t, N.knows r → N.knowsU t → Decisions F T r t →
      ∃ x, N.knowsU x ∧ T.decides r x ∧ t ≤ x)
    {q : Plan A L} (mq : Contains F M α q) :
    {x | ∃ u, Good F α u ∧ Through F α u q ∧ T.decides u x}.Countable := by
  apply count.mono
  rintro x ⟨u,hu,huq,hx⟩
  obtain ⟨r,t,nr,nt,_,d,hc,z,zx,zt⟩ :=
    m u hu (contains_mono F huq mq) _ nd (decisions_dense F T) x
  obtain ⟨y,ny,hy,ty⟩ := choose r t nr nt d
  have eq := T.antichain u r x y hc hx hy ⟨z,zx,zt.trans ty⟩
  exact eq.symm ▸ ny

end Moore.Iteration
