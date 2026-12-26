import Moore.RelativeBlock
import Moore.RelativeCover
import Moore.FutureInduction

/-!
Directly apply earlier Boolean bounds to the product required at the
next successor. Properness supplies the simultaneous countable
reductions. No choice of a prefix interpretation occurs.
-/
namespace Moore.Relative
open Set Traces Mixed Mixed.Block
open Iteration (Language Presentation Cond Rich)
open Iteration.Future (ForceAll ForceBound)
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i α : O} {Q P Idx V S : Type} [Preorder Q] [Preorder P]
  {T : Template} {C : Mixed.Block.Table T Idx S} {time : S → O}

/-- A direct version of the active list plus future bundle split. -/
theorem joint (R : Presentation F i) (keep : ForceAll C time F i)
    (cov : Cover (Cond F R)) (active : time (C.stage (Order.succ i)) = i)
    (U : Bundle S Idx) (late : U.Unused time (Order.succ i)) (words : Idx → Word) :
    Joint (Cond F R) (C.product U) (C.row (Order.succ i) words) := by
  intro J inst u b inj
  let t := C.stage (Order.succ i)
  let current (j : J) : Side S Idx := (t,u j,b j)
  have off (x : U.slots) (y : J) : U.key x ≠ current y := by
    intro e
    have a : time (U.key x).1 = i := (congrArg (fun a => time a.1) e).trans active
    exact (Order.lt_succ i).not_ge ((late x).trans_eq a)
  let names : (U.slots ⊕ J) → Side S Idx := Sum.elim U.key current
  have distinct : Function.Injective names := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (U.key.injective e)
    · exact (off x y e).elim
    · exact (off y x e.symm).elim
    · exact congrArg Sum.inr (inj (congrArg Prod.snd e))
  let _ := Fintype.ofFinite U.slots
  let _ := Fintype.ofFinite J
  let Z : Bundle S Idx := ⟨U.slots ⊕ J,⟨names,distinct⟩⟩
  have live : Z.Unused time i := by
    change ∀ x : U.slots ⊕ J, i ≤ time (names x).1
    rintro (x|x)
    · exact (Order.le_succ _).trans (late x)
    · exact active.ge
  intro I L q l f p big
  let g (a : I) : C.product Z
    | Sum.inl x => (f a).1 x
    | Sum.inr x => (f a).2 x
  obtain ⟨a,c,ne,k,r,ra,rc⟩ := force_rcc cov (keep R Z live) q l g big
  exact ⟨a,c,ne,k,(fun x => r (Sum.inl x),fun x => r (Sum.inr x)),
    ⟨fun x => ra (Sum.inl x),fun x => ra (Sum.inr x)⟩,
    ⟨fun x => rc (Sum.inl x),fun x => rc (Sum.inr x)⟩⟩

theorem static (R : Presentation F i) (keep : ForceAll C time F i)
    (rich : Rich F i) (scheduled : C.Assignments time α) (hi : i < α)
    (U : Bundle S Idx) (late : U.Unused time (Order.succ i)) (words : Idx → Word) :
    Static (Cond F R) (C.product U) (C.row (Order.succ i) words) :=
  ⟨cover R rich,joint R keep (cover R rich) (scheduled.active i hi) U late words,
    scheduled.roots _,scheduled.split _⟩

theorem static_unit (R : Presentation F i) (keep : ForceAll C time F i)
    (rich : Rich F i) (scheduled : C.Assignments time α) (hi : i < α) (words : Idx → Word) :
    Static (Cond F R) Unit (C.row (Order.succ i) words) := by
  have a := static R keep rich scheduled hi Bundle.empty (Bundle.empty_unused _ _) words
  refine ⟨a.cover,?_,a.roots,a.split⟩
  intro J inst u b inj I L q l p s big
  let e : C.product Bundle.empty := fun x => Empty.elim x
  obtain ⟨j,k,ne,c,r,rj,rk⟩ := a.joint J u b inj q l (fun i => (e,(p i).2)) big
  exact ⟨j,k,ne,c,((),r.2),⟨le_rfl,rj.2⟩,⟨le_rfl,rk.2⟩⟩

/-- A prefix assignment of Boolean names for the scheduled words. -/
def votes (x : Idx → ℕ → Continuum.Value Q) (p : Q) (k : Idx × ℕ) (d : Bool) :=
  if d then (x k.1 k.2).atCond p else (x k.1 k.2).no.atCond p

theorem votes_ok (x : Idx → ℕ → Continuum.Value Q) : Votes (votes x) := by
  constructor
  · rintro p q k (_|_) le h
    · exact (x k.1 k.2).no.down le h
    exact (x k.1 k.2).down le h
  rintro p k (_|_) (_|_) u v
  · rfl
  · exact (u p le_rfl v).elim
  · exact (v p le_rfl u).elim
  rfl

theorem bound (R : Presentation F i) (keep : Iteration.Future.Keeps C time F i)
    (rich : Rich F i) (scheduled : C.Assignments time α) (hi : i < α)
    (U : Bundle S Idx) (late : U.Unused time (Order.succ i))
    (x : Idx → ℕ → Continuum.Value (Cond F R))
    (M : Set (Cond F R × Label Idx V (C.product U)))
    (anti : Antichain (C.row (Order.succ i) (fun _ _ => false)) (votes x) M)
    (p : Cond F R) : ∃ q ≤ p, (possible M q).Countable :=
  (static R keep.force rich scheduled hi U late _).bound (votes_ok x) M anti p

end
end Moore.Relative
