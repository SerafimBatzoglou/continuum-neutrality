import Moore.GroundPreparation
import Moore.PathSegments
import Continuum.RaisedClub
import Continuum.TableTruth

/-!
# Interpreting the prepared diamond sequence

Each row of D codes a subset of the ordinal indexing the row. For any
subset X of ω₁ the hit set consists of i where row i equals X ∩ i.
The stationarity test quantifies over arbitrary internal club subsets.
-/

namespace Moore.Common
open Cardinal Continuum Value StationaryName FiniteHeight
open SmallName (Coordinates)
open Moore.Iteration.Ground.Add (Diamond)
noncomputable section

variable {P : Type} [Preorder P]

def hits (D : Mu → Name ℵ₁ P) (X : Name ℵ₁ P) (i : Mu) : Value P :=
  ⨅ j, let b := X j ⊓ Value.const P (j < i)
       ((D i j)ᶜ ⊔ b) ⊓ (bᶜ ⊔ D i j)

theorem hits_iff (D : Mu → Name ℵ₁ P) (X : Name ℵ₁ P) (i : Mu) (p : P) :
    (hits D X i).atCond p ↔
      ∀ j, ∀ q ≤ p, (D i j).atCond q ↔ (X j).atCond q ∧ j < i := by
  simp only [hits,all_at,inf_at,imp_at]
  exact ⟨fun h j q l => ⟨(h j).1 q l,(h j).2 q l⟩,
    fun h j => ⟨fun q l => (h j q l).mp,fun q l => (h j q l).mpr⟩⟩

theorem diamond_stationary (h : Diamond P) :
    ∃ D : Mu → Name ℵ₁ P, ∀ X p, StationaryAt (hits D X) p := by
  obtain ⟨D,sub,guess⟩ := h
  refine ⟨D,?_⟩
  intro X p q _ c hc
  apply (some_at ..).mpr
  intro r l
  obtain ⟨s,k,i,m,e⟩ := guess X c r (hc.down l)
  refine ⟨s,k,i,(hits_iff ..).mpr ?_,m⟩
  intro j v d
  exact ⟨fun u => ⟨(e j (sub i j v u) v d).mp u,sub i j v u⟩,
    fun u => (e j u.2 v d).mpr u.1⟩

def stationarity [Nonempty P] (Y : Name ℵ₁ P) : Value P :=
  ((Coordinates.ord P (ℵ₁ : Cardinal.{0}).ord).existsRel fun c =>
    Raised.club c ⊓ (⨆ i, Y i ⊓ c i)ᶜ)ᶜ

theorem stationary_value [Nonempty P] (Y : Name ℵ₁ P) (h : ∀ p, StationaryAt Y p) :
    stationarity Y = ⊤ := by
  rw [stationarity,Coordinates.existsRel_eq,compl_eq_top]
  apply bot_unique
  apply iSup_le
  intro c p m
  exact m.2 p le_rfl (h p p le_rfl c ((Raised.club_iff _).mp m.1))

/-- Quantification over a binary relation, a subset, and all club subsets.
The order and the ordinal coordinates are the checked ones. -/
def diamondValue (P : Type) [Preorder P] [Nonempty P] : Value P :=
  let A := Coordinates.ord P (ℵ₁ : Cardinal.{0}).ord
  A.binary A fun D => (A.existsRel fun X => (stationarity (hits D X))ᶜ)ᶜ

theorem diamond_value [Nonempty P] (h : Diamond P) : diamondValue P = ⊤ := by
  obtain ⟨D,d⟩ := diamond_stationary h
  unfold diamondValue
  dsimp only
  rw [SmallName.Coordinates.binary_eq]
  apply top_unique
  apply le_iSup_of_le D
  rw [SmallName.Coordinates.existsRel_eq]
  have e (X : Name ℵ₁ P) : stationarity (hits D X) = ⊤ := by
    exact stationary_value _ (d X)
  simp only [e,compl_top,iSup_bot,compl_bot,le_refl]

private def Guessing (I : Type) [LinearOrder I] : Prop :=
  ∃ D : I → Set I, ∀ X : Set I, IsStationary {i | D i = X ∩ Set.Iio i}

/-- At the two-valued interpretation, the graph-name challenge means
exactly the diamond principle used in the path family construction. -/
theorem diamond_unit : Diamond Unit ↔ PathFamily.Diamond := by
  change Diamond Unit ↔ Guessing (Ordinal.omega 1).ToType
  rw [← ord_aleph]
  constructor
  · intro h
    obtain ⟨D,d⟩ := diamond_stationary h
    refine ⟨fun i => {j | (D i j).atCond ()},?_⟩
    intro X C hc
    let f (j : Mu) := Value.const Unit (j ∈ X)
    obtain ⟨_,_,i,hit,hi⟩ := (some_at ..).mp
      (d f () () le_rfl _ (StationaryName.ground hc ())) () le_rfl
    exact ⟨i,Set.ext fun j => (hits_iff ..).mp hit j () le_rfl,hi⟩
  rintro ⟨D,d⟩
  refine ⟨fun i j => Value.const Unit (j ∈ D i ∩ Set.Iio i),fun _ _ _ m => m.2,?_⟩
  intro f c p hc
  obtain ⟨i,e,m⟩ := d (Tower.Eval.Truth.points f) (Tower.Eval.Truth.club hc)
  refine ⟨p,le_rfl,i,m,?_⟩
  intro j lt r _
  change j ∈ D i ∩ Set.Iio i ↔ (f j).atCond ()
  rw [show D i = _ from e]
  exact ⟨fun h => h.1.1,fun h => ⟨⟨h,lt⟩,lt⟩⟩

end
end Moore.Common
