import Moore.GroundPair
import Moore.ChartSetup

/-!
The parameters of a guard game consist of a finite support below
the master node and finitely many decorations from its body.
-/
namespace Moore.Iteration.Chart
open Traces Set Ordinal Reading Successor Skolem Skolem.Tag
open Game.Forced (Along ChainAt)
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
  {X Z J U : Type} [PartialOrder X] [OrderBot X] [Preorder U]
  {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
  {H : Skeleton A L B} {D : O → Signals A L} {i : O}
  {R : Presentation (H.language D) i}
  (V : Chart (H.language D) i P)
  {E : DenseFamily A L U}

open Stage (FiniteParts parts_count)
variable {m : X} {S : Set (Tag A L U)} (G : Geometry (H.language D))
    {C : AntichainChoice U}

def lower (S : Set (Tag A L U)) : Set X :=
  {x | x = ⊥ ∨ raw (H.name (V.node x)) ∈ S}

def decor (S : Set (Tag A L U)) : Set Z :=
  {z | raw (V.item z) ∈ S}

omit [Preorder U] in
include G in
theorem count_lower (cnt : S.Countable) : (V.lower S).Countable := by
  let f (x : X) : Tag A L U := raw (H.name (V.node x))
  let low := {x | x ≠ ⊥ ∧ f x ∈ S}
  have sub : MapsTo f low S := fun _ m => m.2
  have inj : InjOn f low := by
    intro x hx y hy eq
    exact V.injective x y hx.1 hy.1 (congrArg Subtype.val (G.coding
      (a₁ := ⟨V.node x,(V.legal x hx.1).1⟩) (a₂ := ⟨V.node y,(V.legal y hy.1).1⟩)
      (raw.inj eq)))
  apply ((countable_singleton (⊥ : X)).union (sub.countable_of_injOn inj cnt)).mono
  intro x h
  exact or_iff_not_imp_left.mpr fun ne => ⟨ne,h.resolve_left ne⟩

omit [Preorder U] in
theorem count_decor (cnt : S.Countable) : (V.decor S).Countable :=
  cnt.preimage (f := fun z => raw (V.item z)) (fun _ _ e => V.item.injective (raw.inj e))

omit [Preorder U] in
include G in
theorem supports {T : Finset X → Finset Z → Set (Tag A L U) → Prop}
    (h : ∀ N B, Often (T N B)) :
    Often fun S => ∀ N ∈ FiniteParts (V.lower S), ∀ B ∈ FiniteParts (V.decor S), T N B S := by
  apply Often.finite (fun S => FiniteParts (V.lower S))
    (fun _ cnt => parts_count (V.count_lower G cnt))
  · intro S N m
    let f (x : X) : Tag A L U := raw (H.name (V.node x))
    let X' := {x ∈ (↑N : Set X) | x ≠ ⊥}
    refine ⟨f '' X',?_,(N.finite_toSet.subset (show X' ⊆ ↑N from fun _ k => k.1)).image _,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (show x ∈ V.lower S from m hx.1).resolve_left hx.2
    intro x hx
    exact or_iff_not_imp_left.mpr fun ne => ⟨x,⟨hx,ne⟩,rfl⟩
  intro N
  apply Often.finite (fun S => FiniteParts (V.decor S))
    (fun _ cnt => parts_count (V.count_decor cnt)) _ (h N)
  intro S B mb
  let f (z : Z) : Tag A L U := raw (V.item z)
  exact ⟨f '' (↑B : Set Z),image_subset_iff.mpr mb,B.finite_toSet.image _,
    fun _ a => mem_image_of_mem _ a⟩

omit [Preorder U] in
theorem traces (nm : m ≠ ⊥) (em : V.node m = H.proj (objects S) (Order.succ i)) :
    Iio m ⊆ V.lower S ∧ V.decor S = P.body m := by
  constructor
  · intro x hx
    apply or_iff_not_imp_left.mpr
    intro ne
    have h := (V.below x m ne nm).mp hx
    rw [em] at h
    exact h.2.1.1
  ext z
  rw [← V.contains _ _ nm,em]
  exact ⟨fun h => ⟨h,V.level _⟩,fun h => h.1⟩

theorem exact_lower (std : Standard G C S)
    (nm : m ≠ ⊥) (em : V.node m = H.proj (objects S) (Order.succ i)) :
    V.lower S = Iio m := by
  apply Subset.antisymm _ (V.traces nm em).1
  rintro x (e | hx)
  · exact e ▸ bot_lt_iff_ne_bot.mpr nm
  by_cases nx : x = ⊥
  · rw [nx]; exact bot_lt_iff_ne_bot.mpr nm
  have av := V.legal x nx
  have low := H.internal_proj_below std.model av.1 hx av.2.2.1.2
  have eq : H.proj (V.node x) (Order.succ i) = V.node x :=
    inter_eq_self_of_subset_left av.2.2.2.1
  rw [eq,← em] at low
  exact (V.below x m nx nm).mpr low

omit [Preorder U] in
theorem node_marks (setup : V.Setup R) (nm : m ≠ ⊥)
    (em : V.node m = H.proj (objects S) (Order.succ i)) :
    P.node m = points c S (H.language D) := by
  ext j
  rw [P.proj,← (V.traces nm em).2]
  change raw (V.item (P.stamp j)) ∈ S ↔ _
  rw [setup.stamp]
  rfl

end
end Moore.Iteration.Chart
