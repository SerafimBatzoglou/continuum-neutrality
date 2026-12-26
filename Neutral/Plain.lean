import Neutral.Goal
import Neutral.Observe
/-! Convenient applications that avoid unit-forcing encodings in
the prepared model. -/
namespace Neutral
open Moore Cardinal Logic Continuum
noncomputable section
variable {θ κ : Cardinal.{0}} {a b : Claim}

theorem countableList (inf : ℵ₀ ≤ κ) (p : κ ^ ℵ₀ ≤ κ) :
    Target.OmegaList Unit κ := by
  have cc : Continuum.CCC Unit := fun _ _ => Set.to_countable _
  exact Target.omegaList (Local.of_proper (PhiTree.ccc_proper cc)) inf p
    (mk_le_aleph0.trans inf)

theorem concretePath (h : Iteration.Ground.Prepared θ) (l : θ < κ) (p : κ ^ ℵ₀ ≤ κ)
    (d : PathFamily.Diamond) (m : κ ≤ 2 ^ (ℵ₁ : Size)) (a b : Claim) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Target.Effects P θ ∧
      Realizes P (second b) κ ∧ Realizes P (Initial.Z a) κ := by
  obtain ⟨P,o,n,v⟩ := Local.result h l p d m
  exact ⟨P,o,n,Target.effects h v.2.1 v.1.chain v.1.second,
    ⟨Boolean.second_large v.1 l v.2.2.1,v.2.2.2.2⟩,Initial.path v a⟩

theorem concreteRandom (h : PhiTree.PFA) (l : ℵ_ 2 < κ) (p : κ ^ ℵ₀ ≤ κ)
    (t : BName.FullHeight (Random.OrderP κ)) (a b : Claim) :
    let P := Random.OrderP κ
    Stable P ∧ Realizes P (first a) κ ∧ Realizes P (Initial.X a) κ ∧
      Realizes P (Initial.Y b) κ := by
  have r := countableList ((aleph0_le_aleph _).trans l.le) p
  obtain ⟨o,c,k,e,z,_⟩ := Random.literalP h l r (randomPhi _ t) a
  exact ⟨⟨c,k⟩,⟨z,e⟩,Initial.large o ⟨randomPhi _ t,e⟩ a b⟩

theorem concreteWeak (h : Available) (l : ℵ_ 2 ≤ κ) (p : κ ^ ℵ₀ ≤ κ) (a b : Claim) :
    let P := Random.OrderP κ
    Stable P ∧ Realizes P (first a) κ ∧ Realizes P (Initial.X a) κ ∧
      Realizes P (Initial.Y b) κ := by
  have i := (aleph0_le_aleph _).trans l
  have size : ℵ₁ ≤ #(ℕ × Index κ) := by
    have sub : #(Index κ) ≤ #(ℕ × Index κ) :=
      mk_le_of_injective (f := fun j => ((0 : ℕ),j)) (fun _ _ e => congrArg Prod.snd e)
    rw [mk_ord_toType] at sub
    exact (aleph_le_aleph.mpr one_le_two).trans (l.trans sub)
  have u : Boolean.Forces (Random.OrderP κ) phi :=
    Random.phi_of_budgeted (Random.Pull.budget size h.small.2)
  obtain ⟨s,r⟩ := h.high l (countableList i p) a
  exact ⟨s,r,Initial.large (Random.outcome i p) ⟨u,r.2⟩ a b⟩

theorem onPaper (a b : Claim) :
    ∃ P Q : Claim, P = first a ∧ Q = second b ∧
      (PhiTree.PFA → P.TrueIn ∧ Q.TrueIn) ∧
      (ALM.Manuscript a b → Construction a b P Q) ∧
      (ALM.Manuscript a b → (Initial.X a).TrueIn → (Initial.Y b).TrueIn →
        (Initial.Z a).TrueIn → (𝔠 : Size) = ℵ_ 2) :=
  ⟨_,_,rfl,rfl,fun h => Compact.pfa_joint h a b,
    fun m => construction m.inputs,fun m => Initial.exactSize m.inputs⟩

end
end Neutral
