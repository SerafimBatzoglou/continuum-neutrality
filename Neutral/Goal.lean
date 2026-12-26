import Neutral.WFinish
import Neutral.Segment
/-! The same finite sentence constructors in all the component
implications. The inputs for a later forcing belong in the model
obtained from the previous forcing. -/
namespace Neutral
open Moore Logic Continuum Cardinal
open Long (Source)
open Long.Aside (Labels)
open Long.Weak (Transport)
noncomputable section
abbrev Size := Cardinal.{0}
abbrev IndexOrd := Ordinal.{0}

def SmallFirst (a P : Claim) :=
  ∀ {θ : Size} {M : Size → Prop} (s : Source θ M) (t : Long.Aside.Tests (Labels s)),
    Long.Aside.Preservation t → Long.Aside.Single s a t → (𝔠 : Size) = ℵ₁ →
    let _ := (Long.Aside.order s a t).last
    let R := Long.Whole (Labels s)
    #R ≤ θ ∧ CHDom.Frame R θ ∧ Target.Effects R θ ∧ Boolean.Forces R a ∧ Realizes R P ℵ₁

def SmallSecond (a b P Q : Claim) :=
  ∀ {t : CH.Tests}, CH.Rules b t → (𝔠 : Size) = ℵ₁ → a.TrueIn →
    let _ := (CH.iterate b t).last
    P.TrueIn ∧ Stable CH.Whole ∧ Realizes CH.Whole Q ℵ₁

def InPrepared (P Q : Claim) :=
  ∀ {N S : Type}, Transport N S →
    P.TrueIn ∧ Q.TrueIn ∧ (𝔠 : Size) = ℵ_ 2 ∧
      ∀ κ : Size, ℵ_ 2 ≤ κ → Target.OmegaList Unit κ →
        Stable (Random.OrderP κ) ∧ Realizes (Random.OrderP κ) P κ

structure Construction (a b P Q : Claim) : Prop extends FixedPair a b P Q where
  chA : SmallFirst a P
  chB : SmallSecond a b P Q
  weakGround : ∀ {θ : Size}, θ.IsInaccessible → ∀ t : Long.Weak.Tests θ,
    Long.Weak.Preservation t → Long.Weak.Single t → Long.Weak.Prepared t
  weakFamily : InPrepared P Q
  ground : ∀ {θ κ : Size}, θ.IsInaccessible → θ < κ → κ ^ ℵ₀ ≤ κ →
    #Adjust.Begin < θ ∧ ShortClosed ℵ₁ Adjust.Begin ∧
      Common.powerSetSize Adjust.Begin ℵ₀ ℵ₁ = ⊤ ∧
      Long.Weak.Stays Adjust.Begin θ ∧ StationaryName.RegularIn θ Adjust.Begin ∧
      Target.OmegaList Adjust.Begin κ
  afterCH : ∀ {θ κ : Size}, θ.IsInaccessible → (𝔠 : Size) = ℵ₁ →
    θ < κ → κ ^ ℵ₀ ≤ κ → Target.Start θ κ
  allLabels : ∀ {θ : Size}, θ.IsInaccessible → Preparation.GCH →
    ∀ κ > θ, ℵ₀ < κ.ord.cof → Target.Start θ κ
  allPositions : ∀ {θ : Size}, θ.IsInaccessible → Preparation.GCH →
    ∀ η, Target.Admissible η → Target.Final θ.ord η = ℵ₁ ∨ Target.Final θ.ord η = θ ∨
      θ < Target.Final θ.ord η ∧ Target.Start θ (Target.Final θ.ord η)
  adjusted : ∀ {θ : Size}, θ.IsInaccessible → ∀ η, Target.Admissible η →
    η = 1 ∨ ∃ β, 2 + β = η ∧ Adjust.Good β ∧ Target.Final θ.ord η = Target.label θ β ∧
      (Adjust.Covered θ β → Target.label θ β ^ ℵ₀ = Target.label θ β)
  necessary : ∀ η : IndexOrd, (𝔠 : Size) = ℵ_ η → Target.Admissible η

theorem construction {a b : Claim} (m : ALM.Inputs a b) :
    Construction a b (first a) (second b) where
  toFixedPair := fixed m
  chA := by
    intro θ M s t pr r ch
    obtain ⟨sz,_,fr,g,v,w⟩ := Long.Aside.result pr r ch
    exact ⟨sz,fr,g,v,w⟩
  chB := fun r h u => afterA m r h u
  weakGround := fun h _ pr r => Long.Weak.result h pr r
  weakFamily := fun d => Long.Weak.finish d m
  ground := by
    intro θ κ h l k
    obtain ⟨s,r,u,_⟩ := Adjust.retains h
    exact ⟨Adjust.beginSize h,Adjust.beginCH.1,Adjust.beginCH.2.2,s,r,u _ l.le k⟩
  afterCH := Target.start
  allLabels := fun h g _ => Target.gchStart h g
  allPositions := by
    intro θ h g η d
    rcases Target.position_choices h g η d with ⟨_,e⟩|⟨_,e⟩|⟨β,_,_,e,l,v⟩
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr (e.symm ▸ And.intro l v))
  adjusted := Adjust.adjusted
  necessary _ := Target.necessary

theorem uniform (a b : Claim) :
    ∃ P Q : Claim, P = first a ∧ Q = second b ∧
      (PhiTree.PFA → P.TrueIn ∧ Q.TrueIn) ∧
      (ALM.Inputs a b → Construction a b P Q) :=
  ⟨_,_,rfl,rfl,fun h => Compact.pfa_joint h a b,fun m => construction m⟩

end
end Neutral
