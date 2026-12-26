import PaperII.CHFirstRequest
import PaperII.TowerStep
import Moore.GameClosure

/-! # Countable support for game rewards at the prefix

There is one additional dense requirement per finite tuple of parameters.
The prefix lower bound controls all answers even after further extension.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)

open Neutral.ListStep.Tower (next_high)
open Game.Forced

theorem mu_limit {Y : Set I} (c : Y.Countable) (d : Y.Nonempty)
    (init : ∀ i ∈ Y, ∀ j ≤ ListStep.Tower.next i, j ∈ Y) :
    ∃ ν, Limit ν ∧ Y = Iio ν := by
  obtain ⟨b,hb⟩ := Reading.bound c
  obtain ⟨δ,hd,least⟩ := wellFounded_lt.has_min {i | i ∉ Y}
    ⟨b,fun m => lt_irrefl _ (hb _ m)⟩
  have e (i) : i ∈ Y ↔ i < δ :=
    ⟨fun x => lt_of_not_ge fun l => hd (init i x δ (l.trans (next_high _).le)),
      fun l => by_contra fun a => least i a l⟩
  obtain ⟨i,hi⟩ := d
  exact ⟨δ,⟨⟨i,(e _).mp hi⟩,
    fun i l => ⟨_,next_high i,(e _).mp (init i ((e _).mpr l) _ le_rfl)⟩⟩,
    Set.ext e⟩

namespace Request
variable {e} (z : Request e)

theorem protection (h : Total P) (K : Game.Cuts a b c) : Protects K z.result := by
  intro Z cnt f i p
  let u := up K.mu.le
  let D (t : Finset c.ToType) := {r | ∃ x, (z.decide t).pick r x}
  let U (t : Finset c.ToType) := u ⁻¹' (↑t : Set c.ToType)
  let more (t : Finset c.ToType) (r : P) := z.result r t ∪
    (⋃ j ∈ U t, u '' Iio (ListStep.Tower.next (ListStep.Tower.next j))) ∪
    (⋃ j ∈ U t, (fun x => u (f x j)) '' (↑t : Set _))
  have sm (t) (r) : (more t r).Countable := by
    have g := t.countable_toSet.preimage (up_mono K.mu.le).injective
    exact ((z.result_small r t).union (g.biUnion fun _ _ =>
      (Branches.initial_countable _).image _)).union (g.biUnion fun _ _ =>
        t.countable_toSet.image _)
  obtain ⟨q,l,Y,y,sub,b⟩ := batch h p (insert (u i) Z) (cnt.insert _) D
    (fun t => (z.decide t).full) more sm
  have init (j : I) (m : u j ∈ Y) (k : I) (w : k ≤ ListStep.Tower.next j) : u k ∈ Y := by
    obtain ⟨_,_,_,s⟩ := b {u j} (by simpa using m)
    exact s (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self _,
      k,w.trans_lt (next_high _),rfl⟩)))
  obtain ⟨ν,v,eq⟩ := mu_limit (y.preimage (up_mono K.mu.le).injective)
    ⟨i,sub (mem_insert _ _)⟩ init
  refine ⟨q,l,ν,eq.le (show i ∈ u ⁻¹' Y from sub (mem_insert _ _)),Y,
    (subset_insert _ _).trans sub,v,eq,?_,?_⟩
  · intro x hx j hj
    have m : u j ∈ Y := eq.ge (show j ∈ Iio ν from hj)
    obtain ⟨_,_,_,s⟩ := b {u j,x} (by simp only [Finset.coe_insert,Finset.coe_singleton]; exact insert_subset m (singleton_subset_iff.mpr hx))
    apply (show u ⁻¹' Y ⊆ Iio ν from eq.le)
    exact s (Or.inr (mem_iUnion₂.mpr ⟨j,show u j ∈ ({u j,x} : Finset _) from Finset.mem_insert_self ..,x,by simp,rfl⟩))
  intro r g t h
  obtain ⟨w,k,n,j⟩ := b t h
  exact (z.result_sub (g.trans n) k).trans fun _ m => j (Or.inl (Or.inl m))

theorem small_cc (h : #P < Order.cof a.ToType) : ChainCondition (Order.cof a.ToType) P := by
  intro f
  have b : ¬Function.Injective f := fun inj =>
    h.not_ge ((mk_ord_toType _).symm.le.trans (mk_le_of_injective inj))
  obtain ⟨i,j,k,l⟩ := Function.not_injective_iff.mp b
  exact ⟨i,j,l,f i,le_rfl,k.le⟩

theorem begins (h : Total P) (sm : #P < Order.cof a.ToType) :
    Starts T.cuts.toCuts z.result :=
  starts _ _ (small_cc sm) le_rfl (z.protection h _)

theorem bounds (sm : #P < Order.cof a.ToType) :
    ∃ L, Bounded (pay T.cuts.toCuts z.result) L :=
  limits _ T.cuts.sizes (small_cc sm) le_rfl (pay_down _ _)

end Request

end
end PaperII.CHFirst
